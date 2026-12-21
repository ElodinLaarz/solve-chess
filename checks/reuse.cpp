// Find closed defenses, transfers and returns without growing the frontier.
// Only row numbers and legal moves are hints to the independent verifier.
#include "book.hpp"
#include <atomic>
#include <thread>

namespace {
std::vector<Row> rows;
std::unordered_map<Key, size_t, Hash> indexOf;
std::vector<std::string> plan;
std::atomic<size_t> cursor{0};

// On a repeated White turn the same plan can be used again. A terminal
// White turn is also safe. A cap only abandons this search.
struct Search {
    int left = 22000;
    std::vector<Key> past;
    std::vector<Move> path;
    std::string lines;

    bool visit(const Board &b, int depth, int quiet, bool record) {
        if (left <= 0) return false;
        return b.any([&](Move m, const Board &q) {
            if (--left < 0) return false;
            Key k = key(q);
            const bool back = std::find(past.begin(), past.end(), k) != past.end();
            const auto mark = lines.size();
            if (record) path.push_back(m);
            past.push_back(k);
            bool moved = false;
            const bool escape = !back && q.any([&](Move a, const Board &r) {
                moved = true;
                if (depth == 1) return true;
                if (record) path.push_back(a);
                bool answer = visit(r, depth-1, quiet - !q.check(), record);
                if (record) path.pop_back();
                return !answer;
            });
            past.pop_back();
            if (record) {
                if (!moved) {
                    lines += "line";
                    for (Move d : path) lines += " " + d.text();
                    lines += "\n";
                }
                if (escape) lines.resize(mark);
                path.pop_back();
            }
            return !escape;
        }, quiet == 0 || depth == 1);
    }
};

// A cooperative mate certifies that neither player started in a dead
// position. Its moves need not belong to the non-losing strategy.
bool live(const Board &b, int depth, std::string &path) {
    if (!depth) return mate(b);
    return b.any([&](Move m, const Board &q) {
        if (!live(q, depth-1, path)) return false;
        path = " " + m.text() + path;
        return true;
    }, depth == 1);
}

void searchDefenses() {
    for (;;) {
        const size_t i = cursor++;
        if (i >= rows.size()) return;
        for (int quiet : {0, 1}) {
            if (!Search{}.visit(rows[i].b, 9-quiet, quiet, false)) continue;
            Search proof;
            if (!proof.visit(rows[i].b, 9-quiet, quiet, true)) std::terminate();
            std::string witness;
            for (int d = 1; d <= 5 && witness.empty(); ++d) live(rows[i].b, d, witness);
            if (!witness.empty())
                plan[i] = "hold " + std::to_string(i) + witness + "\n" + proof.lines;
            break;
        }
    }
}

// Try the strongest target first. The low bit is the turn, followed
// by the effective en passant field and the four castling rights.
size_t find(const Board &b, int clock, bool exact) {
    const Key k = key(b);
    if (exact) {
        auto j = indexOf.find(k);
        if (j != indexOf.end() && rows[j->second].tick <= clock) return j->second;
    }
    for (int mask = 7; mask > 0; --mask) {
        if ((mask & 4) && !(k.back() & 126)) continue;
        if (mask & 3 & b.rights) continue;
        Key g = k;
        g.back() |= 128 * (mask & 3);
        if (mask & 4) g.back() &= ~Mask(126);
        auto j = indexOf.find(g);
        if (j != indexOf.end() && rows[j->second].tick <= clock && plan[j->second].empty())
            return j->second;
    }
    return rows.size();
}

void reuse() {
    std::vector<bool> keep(rows.size()), used(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) {
        if (keep[i] || !plan[i].empty()) continue;
        size_t j = find(rows[i].b, rows[i].tick, false);
        if (j == rows.size()) continue;
        keep[j] = true;
        plan[i] = "grant " + std::to_string(i) + "\n";
    }
    // An exact return can use a simultaneous proof. For a transfer the
    // provider must remain independent even if it occurs later in the file.
    std::vector<std::pair<size_t,bool>> targets;
    for (size_t i = 0; i < rows.size(); ++i) {
        if (keep[i] || !plan[i].empty()) continue;
        const Row &r = rows[i];
        r.b.any([&](Move m, const Board &q) {
            targets.clear();
            int n = tick(r.b, m, r.tick);
            bool bad = q.any([&](Move a, const Board &p) {
                size_t j = find(p, tick(q,a,n), true);
                if (j == rows.size()) return true;
                bool transfer = key(p) != key(rows[j].b);
                if (transfer && j == i) return true;
                targets.emplace_back(j,transfer);
                return false;
            });
            if (bad || targets.empty()) return false;
            for (auto [j,transfer] : targets) {
                if (transfer) keep[j] = true;
                used[j] = true;
            }
            plan[i] = "reply " + std::to_string(i) + " " + m.text() + "\n";
            return true;
        });
    }
    for (size_t i = 0; i < rows.size(); ++i) {
        if (!plan[i].empty()) std::cout << plan[i];
        else if (used[i] || keep[i]) std::cout << "keep " << i << '\n';
    }
}
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: reuse INPUT JOBS");
    int jobs = std::stoi(argv[2]);
    if (jobs < 1 || jobs > 64) throw std::runtime_error("Expected 1 to 64 threads");
    init();
    std::ifstream input(argv[1]);
    std::string line;
    while (std::getline(input,line)) {
        std::istringstream in(line);
        int n;
        if (!(in >> n) || n < 0) throw std::runtime_error("Invalid clock");
        Board b = replay(in);
        if (b.turn != black || !indexOf.emplace(key(b),rows.size()).second)
            throw std::runtime_error("Expected distinct Black turns");
        rows.push_back({b,n,{}});
    }
    if (rows.empty() || !input.eof()) throw std::runtime_error("Incomplete input");
    plan.resize(rows.size());
    std::vector<std::thread> workers;
    for (int i = 0; i < jobs; ++i) workers.emplace_back(searchDefenses);
    for (auto &t : workers) t.join();
    reuse();
    if (!std::cout) throw std::runtime_error("Incomplete output");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
