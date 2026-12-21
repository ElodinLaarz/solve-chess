// Find replies that exhaust all checks and a chosen number of non-checks.
// The replay also needs a live continuation at every leaf.
#include "mating.hpp"
#include <atomic>
#include <thread>

namespace {
struct Node {
    int failed = -1;
    int depth = 100;
    std::vector<std::pair<Move, Move>> edges;
};
std::unordered_map<Key, Node, Hash> cache[4];
int visits = 0;

// The search ignores history. Reuse a suggestion at the same key only
// if it fits the remaining depth. Both replays check every actual path.
Node *solve(const Board &b, int depth, int budget) {
    if (++visits > 10000000) throw std::runtime_error("Search limit reached");
    auto &memo = cache[budget][key(b)];
    if (memo.failed >= depth) return nullptr;
    if (memo.depth <= depth) return &memo;
    int height = 0;
    std::vector<std::pair<Move, Move>> edges;
    bool failed = b.any([&](Move a, const Board &q) {
        int left = budget - !q.check();
        if (left < 0) return false;
        if (!depth) return true;
        // Prefer replies that leave few checks.
        std::vector<std::pair<int, Move>> options;
        q.any([&](Move d, const Board &s) {
            int score = 0;
            s.any([&](Move, const Board &z) {
                score += z.check() ? 20 : 1;
                return false;
            }, !left);
            options.emplace_back(score, d);
            return !score;
        });
        std::stable_sort(options.begin(), options.end(), [](auto x, auto y) {
            return x.first < y.first;
        });
        for (auto &option : options) {
            auto p = q;
            p.apply(option.second);
            auto sub = solve(p, depth-1, left);
            if (!sub) continue;
            height = std::max(height, sub->depth + 1);
            edges.emplace_back(a, option.second);
            return false;
        }
        return true;
    }, !budget);
    // An endpoint must have a nonempty path to mate. If the reply
    // has already ended the game, try another reply before exporting.
    if (!failed && edges.empty() && !b.any([](Move, const Board &) { return true; }))
        failed = true;
    if (failed) {
        memo.failed = std::max(memo.failed, depth);
        return nullptr;
    }
    memo.depth = height;
    memo.edges = std::move(edges);
    return &memo;
}

std::vector<Board> leaves;
std::vector<Path> witnesses;
std::atomic<size_t> cursor{0};

void emit(const Board &b, int depth, int budget) {
    const auto &memo = cache[budget].at(key(b));
    if (memo.depth > depth) throw std::runtime_error("Missing subtree");
    if (memo.edges.empty()) {
        std::cout << 'L' << leaves.size();
        leaves.push_back(b);
        return;
    }
    std::cout << memo.edges.size();
    for (auto [a, d] : memo.edges) {
        Board q = b;
        q.apply(a);
        int left = budget - !q.check();
        q.apply(d);
        std::cout << ' ' << a.text() << ' ' << d.text() << ' ';
        emit(q, depth-1, left);
    }
}

// At a leaf only a cooperative path is needed. Try a series of
// checks on the mating side after the first preparatory move.
bool forcingFinish(const Board &b, int n, Path &path) {
    if (!n) return mate(b);
    return b.any([&](Move m, const Board &q) {
        path.push_back(m);
        if (forcingFinish(q, n-1, path)) return true;
        path.pop_back();
        return false;
    }, n % 2 == 1);
}

void findPath(const Board &b, Path &path) {
    for (int n = 1; n <= 3; ++n)
        if (witness(b, n, path)) return;
    for (int n = 4; n <= 8; ++n)
        if (b.any([&](Move m, const Board &q) {
                path.push_back(m);
                if (forcingFinish(q, n-1, path)) return true;
                path.pop_back();
                return false;
            })) return;
    for (int n = 4; n <= 8; ++n)
        if (witness(b, n, path)) return;
}

void findMates() {
    for (;;) {
        size_t i = cursor++;
        if (i >= leaves.size()) return;
        findPath(leaves[i], witnesses[i]);
    }
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 4) throw std::runtime_error("Usage: compel START NONCHECKS JOBS");
    init();
    std::ifstream in(argv[1]);
    std::string line, extra;
    if (!std::getline(in, line) || std::getline(in, extra) || std::count(line.begin(), line.end(), '\t') != 1)
        throw std::runtime_error("Expected one request");
    std::istringstream moves(line.substr(line.find('\t')+1));
    Board b = replay(moves);
    int budget = std::stoi(argv[2]), jobs = std::stoi(argv[3]);
    if (budget < 0 || budget > 3 || jobs < 1 || jobs > 32) throw std::runtime_error("Bad limits");
    int depth = 0;
    while (depth <= 12 && !solve(b, depth, budget)) ++depth;
    if (depth > 12) throw std::runtime_error("No tree found");
    emit(b, depth, budget);
    std::cout << '\n';
    witnesses.resize(leaves.size());
    std::vector<std::thread> workers;
    for (int i = 0; i < jobs; ++i) workers.emplace_back(findMates);
    for (auto &t : workers) t.join();
    for (auto &path : witnesses) {
        if (path.empty()) throw std::runtime_error("No path to mate");
        std::cout << text(path).substr(1) << '\n';
    }
    if (!std::cout) throw std::runtime_error("Incomplete output");
    std::cerr << leaves.size() << " live leaves at depth " << depth << '\n';
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
