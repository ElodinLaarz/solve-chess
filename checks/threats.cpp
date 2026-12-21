// Search for a full-game defense with checks and mating threats.
// A hypothetical pass filters candidates only. The exported paths branch
// over the opponent's actual legal moves and are checked independently.
#include "book.hpp"
#include <atomic>
#include <future>

namespace {
using Path = std::vector<Move>;

struct Search {
    int fuel, range;
    bool cycles, record;
    std::vector<Key> past;
    Path path;
    std::vector<Path> lines;

    Search(int limit, int span, bool back, bool save)
        : fuel(limit), range(span), cycles(back), record(save) {}

    bool solve(const Board &b, int depth, int quiet) {
        if (fuel <= 0) return false;
        if (depth == 1) return b.any([&](Move m, const Board &q) {
            if (!mate(q)) return false;
            if (record) {
                lines.push_back(path);
                lines.back().push_back(m);
            }
            return true;
        }, true);
        auto tryMove = [&](Move m, const Board &q, int left) {
            if (--fuel < 0) return false;
            const Key k = key(q);
            const bool back = std::find(past.begin(), past.end(), k) != past.end();
            if (back && !cycles) return false;
            const auto mark = lines.size();
            if (record) path.push_back(m);
            past.push_back(k);
            bool moved = false;
            const bool bad = !back && q.any([&](Move a, const Board &r) {
                moved = true;
                if (record) path.push_back(a);
                bool ok = solve(r, depth-1, left);
                if (record) path.pop_back();
                return !ok;
            });
            past.pop_back();
            const bool ok = !bad && (back || moved || q.check());
            if (record) {
                if (!ok) lines.resize(mark);
                else if (!moved) lines.push_back(path);
                path.pop_back();
            }
            return ok;
        };
        if (b.any([&](Move m, const Board &q) { return tryMove(m, q, quiet); }, true))
            return true;
        if (!quiet || fuel <= 0) return false;
        return b.any([&](Move m, const Board &q) {
            if (q.check() || fuel <= 0) return false;
            // Skipping a move is a search heuristic. It never enters a line.
            Board pass = q;
            pass.turn = black;
            pass.ep = -1;
            if (!rush(pass, std::min(range, depth-1), true)) return false;
            return tryMove(m, q, quiet-1);
        });
    }
};

std::string text(const Path &path) {
    std::string out;
    for (Move m : path) out += " " + m.text();
    return out;
}

bool witness(const Board &b, int depth, Path &line) {
    if (!depth) return mate(b);
    return b.any([&](Move m, const Board &q) {
        line.push_back(m);
        if (witness(q, depth-1, line)) return true;
        line.pop_back();
        return false;
    }, depth == 1);
}

std::string proof(size_t i, const Board &b, const std::vector<Path> &lines) {
    Path live;
    std::string out;
    for (const Path &path : lines) {
        out += "line" + text(path) + "\n";
        if (live.empty() || path.size() < live.size()) {
            Board q = b;
            for (Move m : path) q.apply(m);
            if (mate(q)) live = path;
        }
    }
    for (int n = 1; n <= 5 && (live.empty() || int(live.size()) > n); ++n) {
        Path trial;
        if (witness(b,n,trial)) live = trial;
    }
    if (live.empty()) throw std::runtime_error("Missing liveness witness " + std::to_string(i));
    return "hold " + std::to_string(i) + text(live) + "\n" + out;
}

std::vector<std::string> rows, plans;
std::atomic<size_t> cursor{0}, hits{0};

// Different ranges change how fast the candidate budget runs out.
// Record the first short win we can certify. Allow cycles only if the
// search for a mate failed. A failed search makes no claim about value.
std::string search(size_t i, const Board &b) {
    if (!Search(12500,3,true,false).solve(b,7,3) &&
        !Search(3800,5,true,false).solve(b,6,2) &&
        !Search(3500,2,true,false).solve(b,8,3) &&
        !Search(5000,4,true,false).solve(b,9,4)) return {};

    for (bool allow : {false, true}) {
        for (int depth = 1; depth <= 10; ++depth) {
            for (int range = 1; range <= 5; ++range) {
                Search s(45000,range,allow,true);
                if (s.solve(b,depth,4)) return proof(i,b,s.lines);
            }
        }
    }
    throw std::runtime_error("Unable to record proof for row " + std::to_string(i));
}

void run() {
    for (;;) {
        size_t i = cursor++;
        if (i >= rows.size()) return;
        std::istringstream in(rows[i]);
        int clock;
        if (!(in >> clock) || clock < 0) throw std::runtime_error("Invalid clock");
        Board b = replay(in);
        if (b.turn != black) throw std::runtime_error("Expected Black to move");
        plans[i] = search(i,b);
        if (!plans[i].empty()) ++hits;
    }
}
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: threats INPUT JOBS");
    init();
    std::ifstream file(argv[1]);
    std::string row;
    while (std::getline(file,row)) rows.push_back(row);
    if (rows.empty() || !file.eof()) throw std::runtime_error("Invalid input");
    int n = std::stoi(argv[2]);
    if (n < 1 || n > 64 || std::to_string(n) != argv[2]) throw std::runtime_error("Invalid worker count");
    plans.resize(rows.size());
    std::vector<std::future<void>> workers;
    for (int i = 0; i < n; ++i) workers.push_back(std::async(std::launch::async,run));
    for (auto &t : workers) t.get();
    for (const auto &s : plans) std::cout << s;
    if (!std::cout) throw std::runtime_error("Incomplete plans");
    std::cerr << hits << " defenses among " << rows.size() << " requests\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
