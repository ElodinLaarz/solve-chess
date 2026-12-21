// Give one legal reply to every affordable move, at every turn.
// A smaller tree is cheaper to replay. Scores only order the search.
#include "book.hpp"

namespace {
constexpr int cap = 3000000;
struct Plan {
    int size;
    std::string data;
};

Plan evade(const Board &b, int turns, int budget, int limit, bool minimize,
           std::vector<Key> *ancestors) {
    // In loop mode a leaf needs either an earlier key or no affordable
    // attack. Cutting off an open branch at the search depth is invalid.
    if (ancestors) {
        auto k = key(b);
        if (std::find(ancestors->begin(), ancestors->end(), k) != ancestors->end())
            return {0,"back"};
        if (!turns) return {cap,{}};
        ancestors->push_back(k);
    } else if (!turns) return {0,"0"};
    int count = 0, total = 0;
    std::string arms;
    bool lost = b.any([&](Move a, const Board &q) {
        const int left = budget - !q.check();
        if (left < 0) return false;
        Plan best{limit - total,{}};
        // Try replies leaving the fewest checks first.
        std::vector<std::pair<int, Move>> options;
        q.any([&](Move d, const Board &p) {
            int score = 0;
            if (ancestors && std::find(ancestors->begin(), ancestors->end(), key(p)) != ancestors->end())
                score = -1;
            else if (ancestors || turns > 1)
                p.any([&](Move, const Board &r) {
                    score += r.check() ? 16 : 1;
                    return false;
                }, !left);
            options.emplace_back(score,d);
            return !score;
        });
        std::stable_sort(options.begin(),options.end(),[](auto x, auto y) {
            return x.first < y.first;
        });
        for (auto [score,d] : options) {
            if (best.size <= 1) break;
            Board p = q;
            p.apply(d);
            auto next = evade(p,turns-1,left,best.size-1,minimize,ancestors);
            if (next.size+1 < best.size)
                best = {next.size+1, " " + a.text() + " " + d.text() + " " + next.data};
            if (best.size == 1 || (!minimize &&
                (best.size <= 3 || (best.size < limit-total && (ancestors || left))))) break;
        }
        if (best.size >= limit - total) return true;
        ++count;
        total += best.size;
        arms += best.data;
        return false;
    }, !budget);
    if (ancestors) ancestors->pop_back();
    if (lost) return {cap,{}};
    return {total,std::to_string(count) + arms};
}
} // namespace

int main(int argc, char **argv) try {
    const bool loop = argc == 5 && std::string(argv[4]) == "--loop";
    if (argc != 4 && !loop) throw std::runtime_error("Usage: search START TURNS NONCHECKS [--loop]");
    const int turns = std::stoi(argv[2]), budget = std::stoi(argv[3]);
    if (turns < 1 || turns > 20 || budget < 0 || budget > turns)
        throw std::runtime_error("Invalid limits");
    init();
    std::ifstream in(argv[1]);
    std::string row, extra;
    if (!std::getline(in,row) || std::getline(in,extra) ||
        std::count(row.begin(),row.end(),'\t') != 1)
        throw std::runtime_error("Expected one starting history");
    std::istringstream input(row.substr(row.find('\t')+1));
    const Board b = replay(input);
    std::vector<Key> ancestors;
    const auto plan = evade(b,turns,budget,cap,!loop && budget <= 1,loop ? &ancestors : nullptr);
    if (plan.size >= cap) throw std::runtime_error("No tree within search limits");
    std::cout << plan.data << '\n';
    if (!std::cout) throw std::runtime_error("Incomplete plan");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
