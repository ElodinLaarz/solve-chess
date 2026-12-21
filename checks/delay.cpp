// Find opening requests where every move allows promotion or mate
// within the next two opposing turns. Lean checks the promotion proofs.
#include "mating.hpp"
#include <atomic>
#include <thread>

namespace {
bool threat(const Board &p, int turns) {
    // Only a pawn on the seventh rank can promote on White's next move.
    if (turns == 1 && !(p.of(white,pawn) & (Mask(255) << 48))) return rush(p,1);
    return p.any([&](Move a, const Board &q) {
        if (a.promote || mate(q)) return true;
        if (turns == 1) return false;
        bool replied = false;
        bool escape = q.any([&](Move, const Board &r) {
            replied = true;
            return !threat(r,turns-1);
        });
        return replied && !escape;
    });
}

// In three White turns only pawns on ranks five to seven need searching.
// This test concerns promotion only. It never counts mate as promotion.
bool promotes(const Board &p, int turns) {
    auto ranks = ~Mask(0) << (8 * (7-turns));
    if (!(p.of(white,pawn) & ranks)) return false;
    return p.any([&](Move a, const Board &q) {
        if (a.promote) return true;
        if (turns == 1) return false;
        bool replied = false;
        bool escape = q.any([&](Move, const Board &r) {
            replied = true;
            return !promotes(r,turns-1);
        });
        return replied && !escape;
    });
}

void scan(std::ifstream &file, int jobs, bool third) {
    if (jobs < 1 || jobs > 32) throw std::runtime_error("Expected 1 to 32 jobs");
    std::vector<std::string> rows;
    std::string line;
    while (std::getline(file,line)) rows.push_back(line);
    if (rows.empty()) throw std::runtime_error("No requests");
    std::vector<int> fails(rows.size());
    std::atomic<size_t> cursor{0};
    auto run = [&] {
        for (;;) {
            size_t i = cursor++;
            if (i >= rows.size()) break;
            std::istringstream path(rows[i]);
            int n;
            if (!(path >> n)) throw std::runtime_error("Missing clock");
            auto b = replay(path);
            if (b.turn != black) throw std::runtime_error("Expected Black to move");
            bool played = false;
            bool escape = b.any([&](Move, const Board &q) {
                played = true;
                return third ? !promotes(q,3) : !threat(q,2);
            });
            fails[i] = !escape && (!third || played);
        }
    };
    std::vector<std::thread> workers;
    for (int j = 0; j < jobs; ++j) workers.emplace_back(run);
    for (auto &w : workers) w.join();
    for (size_t i = 0; i < rows.size(); ++i)
        if (fails[i]) std::cout << rows[i] << '\n';
    std::cerr << std::count(fails.begin(),fails.end(),1) << " threats in "
              << rows.size() << " requests\n";
}

// A cooperative path to mate certifies that promotion is offered in
// a live game. Reuse a path whenever it works after a different move.
bool shows(Board b, const Path &path) {
    for (auto m : path) {
        if (!b.any([&](Move a, const Board &q) {
            if (a.from != m.from || a.to != m.to || a.promote != m.promote) return false;
            b = q;
            return true;
        })) return false;
    }
    return mate(b);
}

void examples(std::ifstream &file) {
    std::string line;
    while (std::getline(file,line)) {
        std::istringstream row(line);
        std::string clock, moves, d, a;
        std::getline(row,clock,'\t');
        std::getline(row,moves,'\t');
        if (!(row >> d >> a)) throw std::runtime_error("Expected two moves");
        for (bool later : {false,true}) {
            std::istringstream play(moves + (later ? " " + d + " " + a : ""));
            Board b = replay(play);
            std::vector<Path> paths;
            b.any([&](Move m, const Board &q) {
                if (!later && m.text() == d) return false;
                for (const auto &p : paths) if (shows(q,p)) return false;
                Path p;
                for (int n = 1; n <= 6; ++n) if (witness(q,n,p)) break;
                if (p.empty()) throw std::runtime_error("No live path after " + m.text());
                paths.push_back(p);
                return false;
            });
            for (const auto &p : paths) std::cout << text(p).substr(1) << '\t';
            std::cout << '\n';
        }
    }
}
} // namespace

int main(int argc, char **argv) try {
    bool third = argc == 4 && std::string(argv[3]) == "--third";
    if (argc != 2 && argc != 3 && !third)
        throw std::runtime_error("Usage: delay EXAMPLES | delay REQUESTS JOBS [--third]");
    init();
    std::ifstream file(argv[1]);
    if (argc == 2) examples(file);
    else scan(file,std::stoi(argv[2]),third);
    if (!file.eof() || !std::cout) throw std::runtime_error("Incomplete input or output");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
