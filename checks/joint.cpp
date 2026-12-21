// Jointly choose third replies and estimate the cost of covering their
// fourth attacks. This is a proposal only. cover.cpp reconstructs the
// exact graph from the selected rows, and Lean replays both histories.
#include "book.hpp"
#include <unordered_map>
#include <unordered_set>

namespace {
// A collision in this search can spoil a proposal but cannot certify it.
Mask fingerprint(const Board &b) {
    Mask h = 0x56132f4bULL;
    for (auto x : key(b))
        h = std::rotl(h ^ x, 19) * 0x9E3779B97F4A7C15ULL;
    return h;
}
struct Candidate {
    Row row;
    std::vector<int> next;
};
struct Decision {
    std::vector<Candidate> options;
    int chosen = -1;
};
struct Attack {
    std::vector<int> ids;
    int cost;
    int active = 0;
    int label = -1;
};
std::vector<Decision> choices;
std::vector<Attack> requests;
std::vector<std::vector<int>> live;
std::vector<std::pair<Mask, int>> edges;
std::unordered_map<Mask, int> seen;
std::unordered_set<Mask> fixed;
std::ofstream wins;
// Weight a checking move by the number of escapes. Other moves have
// a fixed estimated cost, paid once if several attacks share the reply.
int unit = 1;

constexpr int impossible = -1, covered = -2;
// Intern a fourth attack once. For scoring only, assume we can return to
// any earlier row. The final check enforces the actual clock requirement.
int collect(const Board &b) {
    auto [pos, added] = seen.emplace(fingerprint(b), impossible);
    if (!added) return pos->second;
    if (rush(b, 3, true)) return pos->second = covered;
    size_t start = edges.size();
    int id = int(requests.size());
    int least = unit;
    bool found = false;
    if (b.any([&](Move, const Board &q) {
            Mask f = fingerprint(q);
            if (fixed.contains(f)) return true;
            if (!balanced(q)) return false;
            found = true;
            if (unit > 1 && q.check()) {
                int count = 0;
                q.any([&](Move, const Board &) { return ++count >= least; });
                least = std::min(least, count);
            } else edges.emplace_back(f, id);
            return false;
        })) {
        edges.resize(start);
        return pos->second = covered;
    }
    if (!found) return impossible;
    requests.push_back({{}, least});
    return pos->second = id;
}

// Search deeper on selected lines. Python independently reconstructs
// the continuations before the all-clock defense is checked in Lean.
bool close(const Row &r) {
    if (r.b.any([](Move, const Board &q) { return guard.contains(key(q)); })) return true;
    if (!rush(r.b, 6, true)) return false;
    wins << r.path << "\n";
    return true;
}

void prepare() {
    for (auto &[k, r] : guard) fixed.insert(fingerprint(r.b));
    for (auto &[k, r] : home) fixed.insert(fingerprint(r.b));
    size_t count = 0;
    for (auto &[k, r] : attacks(home, 2)) {
        if (close(r)) continue;
        Decision decide;
        bool back = r.b.any([&](Move m, const Board &q) {
            if (hit(home, r.next(m, q))) return true;
            if (!balanced(q)) return false;
            Candidate c{r.next(m, q), {}};
            if (q.any([&](Move, const Board &a) {
                    int i = collect(a);
                    if (i == impossible) return true;
                    if (i != covered) c.next.push_back(i);
                    return false;
                })) return false;
            if (decide.chosen < 0 || orig.contains(key(q))) decide.chosen = int(decide.options.size());
            decide.options.push_back(std::move(c));
            return false;
        });
        if (back) continue;
        if (decide.options.empty()) throw std::runtime_error("No move after " + r.path);
        count += decide.options.size();
        choices.push_back(std::move(decide));
    }
    seen.clear();
    std::cerr << choices.size() << " decisions, " << count << " options, " << requests.size()
              << " fourth attacks, " << edges.size() << " possible replies\n";

    // A private key can never save a row. Retain only shared destinations.
    std::sort(edges.begin(), edges.end());
    for (size_t i = 0, j; i < edges.size(); i = j) {
        j = i + 1;
        while (j < edges.size() && edges[j].first == edges[i].first) ++j;
        if (j == i + 1) continue;
        for (size_t k = i; k < j; ++k) requests[edges[k].second].ids.push_back(int(live.size()));
        live.emplace_back();
    }
    std::vector<std::pair<Mask, int>>().swap(edges);
    std::cerr << live.size() << " shared keys\n";
}

// Only active attacks in a touched component can change the score.
std::vector<int> work;
bool visit(int i) {
    if (requests[i].label >= 0) return false;
    requests[i].label = int(work.size());
    work.push_back(i);
    return true;
}

// Greedily take the reply with the largest estimated savings. A large
// component falls back to one key per attack during this heuristic pass.
int estimate(size_t first) {
    int n = int(work.size() - first);
    if (n == 1 || n > 63) {
        int sum = 0;
        for (size_t i = first; i < work.size(); ++i) sum += requests[work[i]].cost;
        return sum;
    }
    auto charge = [&](Mask mask) {
        if (unit == 1) return std::popcount(mask);
        int sum = 0;
        while (mask) sum += requests[work[first + pop(mask)]].cost;
        return sum;
    };
    Mask todo = bit(n) - 1;
    int result = 0;
    while (todo) {
        int best = unit;
        Mask take = 0;
        for (Mask remaining = todo; remaining;) {
            int v = work[first + pop(remaining)];
            for (int d : requests[v].ids) {
                if (int(live[d].size()) * unit <= best) continue;
                Mask cover = 0;
                for (int x : live[d]) cover |= bit(requests[x].label - int(first));
                if (int s = charge(cover & todo); s > best) {
                    take = cover;
                    best = s;
                }
            }
        }
        if (best == unit) return result + charge(todo);
        todo &= ~take;
        result += unit;
    }
    return result;
}

int cost(const Candidate &c) {
    int sum = 0;
    auto component = [&](int i) {
        if (!visit(i)) return;
        size_t first = work.size() - 1;
        for (size_t k = first; k < work.size(); ++k)
            for (int d : requests[work[k]].ids)
                for (int v : live[d]) visit(v);
        sum += estimate(first);
    };
    for (int i : c.next) {
        if (requests[i].active) component(i);
        else for (int d : requests[i].ids)
            for (int j : live[d]) component(j);
    }
    for (int id : work) requests[id].label = -1;
    work.clear();
    return sum;
}

void activate(const Candidate &c) {
    for (int id : c.next)
        if (++requests[id].active == 1)
            for (int d : requests[id].ids) live[d].push_back(id);
}
void release(const Candidate &c) {
    for (int id : c.next)
        if (--requests[id].active == 0)
            for (int d : requests[id].ids) std::erase(live[d], id);
}
int difference(const Candidate &c) {
    activate(c);
    int after = cost(c);
    release(c);
    return after - cost(c);
}

void refine() {
    for (auto &d : choices) activate(d.options[d.chosen]);
    std::vector<int> order(choices.size());
    std::iota(order.begin(), order.end(), 0);
    for (int round = 0; round < 10; ++round) {
        int changes = 0;
        for (int i : order) {
            auto &d = choices[i];
            release(d.options[d.chosen]);
            int best = difference(d.options[d.chosen]), which = d.chosen;
            for (int j = 0; j < int(d.options.size()); ++j) {
                if (j == d.chosen) continue;
                if (int now = difference(d.options[j]); now < best) {
                    best = now;
                    which = j;
                }
            }
            if (which != d.chosen) ++changes;
            d.chosen = which;
            activate(d.options[d.chosen]);
        }
        std::cerr << changes << " changed third replies\n";
        if (changes == 0) break;
        std::reverse(order.begin(), order.end());
    }
    for (auto &d : choices) save(home, d.options[d.chosen].row);
    for (auto &[k, r] : attacks(home, 3)) close(r);
    wins.close();
    if (!wins) throw std::runtime_error("Cannot write counterattacks");
    output(home, "home");
    output(guard, "guard");
}
} // namespace

int main(int argc, char **argv) try {
    if (argc == 4 && std::string(argv[3]) == "--pressure") unit = 15;
    else if (argc != 3) throw std::runtime_error("Usage: joint BOOK.tsv ATTACKS.txt [--pressure]");
    init();
    load(argv[1]);
    wins.open(argv[2]);
    prepare();
    refine();
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
