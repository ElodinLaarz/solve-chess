// For each solved exit, find one escape that refutes a checks-only
// mate by the same deadline. Minimize the number of edges to replay.
#include "board.hpp"

namespace {
constexpr int missing = 1000000;

// Store the replies in preorder. A branch costs one edge plus its
// subtree. Stop as soon as no improvement over the incumbent is possible.
int block(const Board& b, int depth, int limit, std::string& trace) {
    if (!depth) return 0;
    int count = 0;
    b.any([&](Move m, const Board& after) {
        int best = limit - count;
        std::string pick;
        after.any([&](Move d, const Board& next) {
            if (best <= 1) return true;
            std::string child;
            int cost = 1 + block(next, depth - 1, best - 1, child);
            if (cost < best) {
                best = cost;
                pick = " " + m.text() + " " + d.text() + child;
            }
            return best == 1;
        });
        count += best;
        trace += pick;
        return count >= limit;
    }, true);
    return count;
}
} // namespace

int main() try {
    init();
    std::string row;
    while (std::getline(std::cin, row)) {
        std::istringstream in(row);
        int depth;
        if (!(in >> depth) || depth < 1) throw std::runtime_error("Expected a positive depth");
        Board b = replay(in);
        int best = missing;
        std::string proof;
        b.any([&](Move d, const Board& next) {
            std::string tree;
            int cost = block(next, depth, best, tree);
            if (cost < best) {
                best = cost;
                proof = d.text() + tree;
            }
            return !best;
        });
        if (best == missing) throw std::runtime_error("No refutation found");
        std::cout << proof << '\n';
    }
    if (std::cin.bad()) throw std::runtime_error("Cannot read input");
    if (!std::cout.flush()) throw std::runtime_error("Cannot write output");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
