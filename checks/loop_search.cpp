// Propose small defenses by playing checks until mate or a return.
// A failed or capped search says nothing about the value. The exporter
// reconstructs the graph and Lean checks all its edges independently.
#include "book.hpp"

namespace {
struct Search {
    int left;
    std::vector<Key> past;
    std::vector<Move> moves;
    std::vector<std::vector<Move>> proof;
    bool exhausted = false;

    bool visit(const Board &p, int turns) {
        if (left <= 0) { exhausted = true; return false; }
        --left;
        return p.any([&](Move d, const Board &b) {
            auto k = key(b);
            const auto mark = proof.size();
            proof.push_back(moves);
            proof.back().push_back(d);
            if (std::find(past.begin(), past.end(), k) != past.end()) return true;

            past.push_back(k);
            moves.push_back(d);
            const bool escape = b.any([&](Move a, const Board &r) {
                if (turns == 1) return true;
                moves.push_back(a);
                bool answer = visit(r, turns - 1);
                moves.pop_back();
                return !answer;
            });
            moves.pop_back();
            past.pop_back();
            if (escape) proof.resize(mark);
            return !escape;
        }, true);
    }
};

int positive(const std::string &s) {
    int x = std::stoi(s);
    if (x < 1 || std::to_string(x) != s) throw std::runtime_error("Invalid search limit");
    return x;
}
}

int main(int argc, char **argv) try {
    if (argc != 5)
        throw std::runtime_error("Usage: loop_search white|black TURNS NODE_BUDGET FILE.tsv");
    const std::string side = argv[1];
    if (side != "white" && side != "black") throw std::runtime_error("Invalid defender");
    const int depth = positive(argv[2]), budget = positive(argv[3]);
    if (depth > 75) throw std::runtime_error("Use a smaller pilot depth");
    std::ifstream file(argv[4]);
    init();
    std::string line;
    int roots = 0, hits = 0, capped = 0;
    while (std::getline(file, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        auto tab = line.find('\t');
        if (tab == std::string::npos || tab != line.rfind('\t'))
            throw std::runtime_error("Expected a clock and moves");
        std::string history = line.substr(tab + 1);
        std::istringstream in(history);
        Board b = replay(in);
        if (b.turn != (side == "black" ? black : white)) continue;
        ++roots;
        for (int n = 1; n <= depth; ++n) {
            Search s{budget, {}, {}, {}};
            if (s.visit(b, n)) {
                std::cout << "start\t" << n << "\t" << line << '\n';
                for (const auto &path : s.proof) {
                    for (size_t i = 0; i < path.size(); ++i)
                        std::cout << (i ? " " : "") << path[i].text();
                    std::cout << '\n';
                }
                ++hits;
                break;
            }
            if (s.exhausted) {
                ++capped;
                break;
            }
        }
    }
    if (!roots || !file.eof() || !std::cout) throw std::runtime_error("Incomplete input or output");
    std::cerr << roots << " requests, " << hits << " candidates, " << capped << " capped\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
