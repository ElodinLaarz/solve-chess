// Cover several defender turns with the same position after a reply.
// An unmerged request keeps its original clock and all its choices.
// This is a search proposal. Lean replays every selected move.
#include "book.hpp"
#include <tuple>

namespace {
struct Edge {
    int source;
    Move move;
};
struct Target {
    std::vector<Edge> inputs;
    int score;
};
struct Indexed {
    size_t fingerprint;
    Edge edge;
};
std::vector<Row> rows;
std::vector<Target> targets;

void loadRequests(const std::string &file, bool mixed) {
    std::ifstream input(file);
    std::string line;
    while (std::getline(input, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream in(line);
        int clock;
        if (std::count(line.begin(), line.end(), '\t') != 1 || !(in >> clock) || clock < 0 || clock >= 100)
            throw std::runtime_error("Bad request " + line);
        Row r{replay(in), clock, line.substr(line.find('\t') + 1)};
        if (r.plies() != 9 && (!mixed || r.plies() != 10))
            throw std::runtime_error("Bad history " + line);
        rows.push_back(r);
    }
    if (rows.empty() || !input.eof()) throw std::runtime_error("Missing requests");
}

Board next(Edge e) {
    auto q = rows[e.source].b;
    q.apply(e.move);
    return q;
}

// Store small fingerprints for the first pass, then reconstruct and
// compare full keys for every possible match, including hash collisions.
void collect(bool filter) {
    std::vector<Indexed> edges;
    for (int i = 0; i < int(rows.size()); ++i)
        rows[i].b.any([&](Move m, const Board &q) {
            edges.push_back({Hash{}(key(q)), {i, m}});
            return false;
        });
    std::sort(edges.begin(), edges.end(), [](const Indexed &a, const Indexed &b) {
        return std::tie(a.fingerprint, a.edge.source) < std::tie(b.fingerprint, b.edge.source);
    });
    int shared = 0;
    for (size_t i = 0, j; i < edges.size(); i = j) {
        j = i + 1;
        while (j < edges.size() && edges[j].fingerprint == edges[i].fingerprint) ++j;
        if (j == i + 1) continue;
        std::map<Key, std::vector<Edge>> groups;
        for (size_t k = i; k < j; ++k) {
            auto e = edges[k].edge;
            groups[key(next(e))].push_back(e);
        }
        for (auto &[k, group] : groups) {
            if (group.size() < 2) continue;
            ++shared;
            auto p = next(group.front());
            if (filter && (!balanced(p) || rush(p, 3))) continue;
            int count = 0;
            p.any([&](Move, const Board &) { ++count; return false; });
            targets.push_back({std::move(group), count});
        }
    }
    std::cerr << rows.size() << " requests, " << edges.size() << " legal replies, "
              << shared << " shared keys, " << targets.size() << " candidates\n";
}

struct Option {
    Mask covers;
    int index;
};
// The default reproduces the published minimum-key experiment.
// Price every legal attack on a proposed target in branching mode.
// Each retained source costs one outstanding defense request.
bool branching = false;
struct Choice {
    int count, score;
    Option pick;
};

struct Component {
    std::vector<int> members, options;
    std::vector<std::vector<Option>> byRow;
    std::unordered_map<Mask, Choice> memo;

    // Cover the first outstanding source or keep it unchanged. Each
    // selected target serves all its still unassigned predecessors.
    Choice solve(Mask mask) {
        if (!mask) return {0, 0, {}};
        if (auto it = memo.find(mask); it != memo.end()) return it->second;
        int i = std::countr_zero(mask);
        auto best = solve(mask & (mask - 1));
        ++best.count;
        best.score += branching ? 1 : 25;
        best.pick = {bit(i), -1};
        for (auto op : byRow[i]) {
            if (std::popcount(mask & op.covers) < 2) continue;
            auto trial = solve(mask & ~op.covers);
            ++trial.count;
            trial.score += targets[op.index].score;
            trial.pick = op;
            if (branching ? std::tie(trial.score, trial.count) < std::tie(best.score, best.count)
                          : std::tie(trial.count, trial.score) < std::tie(best.count, best.score))
                best = trial;
        }
        memo.emplace(mask, best);
        return best;
    }

    int assign(std::vector<int> &local, std::vector<std::string> &moves) {
        int n = int(members.size());
        if (n == 1) return 1;
        if (n >= 64) throw std::runtime_error("Component too large");
        byRow.resize(n);
        for (int i = 0; i < n; ++i) local[members[i]] = i;
        for (int id : options) {
            Mask cover = 0;
            for (auto e : targets[id].inputs) cover |= bit(local[e.source]);
            for (Mask m = cover; m;) byRow[pop(m)].push_back({cover, id});
        }
        Mask mask = bit(n) - 1;
        int cost = solve(mask).count;
        while (mask) {
            auto [covered, id] = memo.at(mask).pick;
            if (id >= 0)
                for (auto e : targets[id].inputs)
                    if (mask & bit(local[e.source])) moves[e.source] = e.move.text();
            mask &= ~covered;
        }
        return cost;
    }
};

void components() {
    std::vector<int> parent(rows.size()), local(rows.size());
    std::iota(parent.begin(), parent.end(), 0);
    auto root = [&](int i) {
        while (parent[i] != i) i = parent[i] = parent[parent[i]];
        return i;
    };
    for (auto &t : targets)
        for (auto e : t.inputs) parent[root(e.source)] = root(t.inputs.front().source);
    std::map<int, Component> parts;
    for (int i = 0; i < int(rows.size()); ++i) parts[root(i)].members.push_back(i);
    for (int i = 0; i < int(targets.size()); ++i)
        parts[root(targets[i].inputs.front().source)].options.push_back(i);
    std::vector<std::string> moves(rows.size(), "-");
    int total = 0;
    size_t largest = 0, states = 0;
    for (auto &[id, part] : parts) {
        total += part.assign(local, moves);
        largest = std::max(largest, part.members.size());
        states += part.memo.size();
        part.memo.clear();
    }
    std::cerr << parts.size() << " components, largest " << largest << ", " << states << " subsets\n";
    std::cerr << std::count(moves.begin(), moves.end(), "-") << " retained, " << total << " total\n";
    for (auto &m : moves) std::cout << m << "\n";
    if (!std::cout) throw std::runtime_error("Cannot write replies");
}
// In a second pass, borrow answers to attacks on *retained* White
// rows. Any intermediate row must handle every legal attack, even a
// capture, countercheck, or attack returning to its own component.
struct Witness {
    int clock;
    Edge edge;
};
using Times = std::unordered_map<Key, int, Hash>;

void relay() {
    Times defenders, attackers;
    std::unordered_map<Key, Witness, Hash> via;
    std::map<Key, Edge> used;
    std::vector<int> keep;
    for (auto &r : rows)
        (r.b.turn == white ? attackers : defenders).emplace(key(r.b), r.tick);
    auto listed = [](const Times &times, const Board &p, int n) {
        auto it = times.find(key(p));
        return it != times.end() && it->second <= n;
    };
    auto back = [&](const Board &p, int n) {
        if (listed(defenders, p, n)) return true;
        return p.any([&](Move m, const Board &q) {
            return listed(attackers, q, tick(p, m, n)) || mate(q);
        });
    };
    int dropped = 0;
    for (int i = 0; i < int(rows.size()); ++i) {
        auto &r = rows[i];
        if (r.b.turn != white) continue;
        if (r.b.any([&](Move a, const Board &p) { return !back(p, tick(r.b, a, r.tick)); })) {
            keep.push_back(i);
        } else {
            std::cout << "local " << i << "\n";
            ++dropped;
        }
    }
    for (int i : keep) {
        auto &r = rows[i];
        r.b.any([&](Move a, const Board &p) {
            int n = tick(r.b, a, r.tick);
            auto [it, fresh] = via.emplace(key(p), Witness{n, {i, a}});
            if (!fresh && it->second.clock > n) it->second = {n, {i, a}};
            return false;
        });
    }
    int direct = 0, helpers = 0;
    for (int i = 0; i < int(rows.size()); ++i) {
        auto &r = rows[i];
        if (r.b.turn != black) continue;
        auto it = via.find(key(r.b));
        if (it != via.end() && it->second.clock <= r.tick) {
            used.emplace(it->first, it->second.edge);
            std::cout << "borrow " << i << "\n";
            ++direct;
            continue;
        }
        r.b.any([&](Move d, const Board &q) {
            if (attackers.contains(key(q))) return false;
            int n = tick(r.b, d, r.tick);
            std::vector<std::pair<Key, Edge>> needed;
            bool escape = q.any([&](Move a, const Board &p) {
                int k = tick(q, a, n);
                auto from = via.find(key(p));
                if (from == via.end() || from->second.clock > k) return !back(p, k);
                if (!listed(defenders, p, k)) needed.emplace_back(from->first, from->second.edge);
                return false;
            });
            if (escape || !balanced(q)) return false;
            used.insert(needed.begin(), needed.end());
            std::cout << "reply " << i << " " << d.text() << "\n";
            ++helpers;
            return true;
        });
    }
    for (auto &[k, e] : used) std::cout << "via " << e.source << " " << e.move.text() << "\n";
    std::cerr << dropped << " derived attacker turns, " << direct << " direct, " << helpers
              << " through helpers, " << used.size() << " borrowed keys\n";
}
} // namespace

int main(int argc, char **argv) try {
    branching = argc == 3 && std::string(argv[2]) == "--branching";
    bool full = argc == 3 && std::string(argv[2]) == "--all";
    bool mixed = argc == 3 && std::string(argv[2]) == "--relay";
    if (argc != 2 && !full && !mixed && !branching) throw std::runtime_error("Usage: fold REQUESTS.tsv [--all|--relay|--branching]");
    init();
    loadRequests(argv[1], mixed);
    if (mixed) relay();
    else {
        collect(!full);
        components();
    }
    if (!std::cout.flush()) throw std::runtime_error("Cannot write output");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
