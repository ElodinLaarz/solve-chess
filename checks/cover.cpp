// Choose the fewest new fourth-reply keys for a fixed opening table.
// Export a separate lower bound certificate. Lean regenerates the replies
// to each listed attack and checks the lower bound without using this DP.
#include "book.hpp"

namespace {
struct Target {
    Row row;
    std::vector<int> attacks;
    int preference;
};
struct Demand {
    Row attack;
    std::vector<int> choices;
    std::vector<std::pair<Key, Move>> rejected;
};
struct Group {
    int cost;
    std::vector<int> members;
};
std::vector<Target> targets;
std::vector<Demand> demands;
std::vector<Group> proof;

void solved(const std::string &file) {
    std::ifstream input(file);
    std::string line;
    while (std::getline(input, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream in(line);
        std::string color, stage;
        int clock;
        if (!(in >> color >> stage >> clock) || color != "White" || stage != "exit")
            throw std::runtime_error("Invalid solved row");
        Board b = replay(in);
        auto it = old.find(key(b));
        if (it == old.end() || it->second.tick != clock || it->second.path != line.substr(line.rfind('\t') + 1))
            throw std::runtime_error("Solved row not in the input book");
        save(exits, it->second);
    }
    if (!input.eof() || exits.empty()) throw std::runtime_error("Missing solved rows");
}

// A key already supplied by the internal table or by a checked
// counterattack needs no additional continuation.
void collect(const std::string &mode) {
    std::map<Key, int> ids;
    auto fourth = attacks(home, 3);
    for (auto &[k, r] : fourth) {
        if (r.b.any([&](Move m, const Board &q) {
                return guard.contains(key(q)) || hit(home, r.next(m, q)) || hit(exits, r.next(m, q));
            })) continue;
        Demand request{r, {}, {}};
        r.b.any([&](Move m, const Board &q) {
            if (mate(q)) throw std::runtime_error("New mate missing from the guard");
            bool good = balanced(q);
            // The queen modes discard all mates in two here. Lean
            // independently checks the lower bound with a smaller set
            // of refutations. Any extra exclusions can only hurt us.
            bool filter = mode == "material" || mode == "queen-material";
            int depth = mode.starts_with("queen") ? 2 : 1;
            if ((filter && !good) || (mode != "legal" && rush(q, depth))) {
                request.rejected.emplace_back(key(q), m);
                return false;
            }
            auto [it, fresh] = ids.emplace(key(q), int(targets.size()));
            Row next = r.next(m, q);
            if (fresh) {
                int prefer = (old.contains(key(q)) ? 100 : 0) - eval(m, q);
                if ((mode == "tactical" || mode == "queen") && good) prefer += 250;
                targets.push_back({next, {}, prefer});
            }
            auto &t = targets[it->second];
            if (next.tick < t.row.tick) t.row = next;
            t.attacks.push_back(int(demands.size()));
            request.choices.push_back(it->second);
            return false;
        });
        if (request.choices.empty()) throw std::runtime_error("No reply after " + r.path);
        demands.push_back(std::move(request));
    }
    std::cerr << fourth.size() << " fourth attacks, " << demands.size() << " need new keys, "
              << targets.size() << " candidates\n";
}

struct Cost {
    int count, tie;
    auto operator<=>(const Cost &) const = default;
};

// Within a component, branch on the target chosen for the first
// uncovered attack. The remaining attacks form a strictly smaller mask.
// The preference is used only among covers of the same cardinality.
void solve(const std::vector<int> &group, std::vector<int> &local) {
    int n = int(group.size());
    if (n > 20) throw std::runtime_error("Component too large for subset DP");
    for (int i = 0; i < n; ++i) local[group[i]] = i;
    std::vector<std::vector<std::pair<int, unsigned>>> options(n);
    std::vector<unsigned> conflict(n);
    for (int i = 0; i < n; ++i) {
        for (int j : demands[group[i]].choices) {
            unsigned covers = 0;
            for (int v : targets[j].attacks) covers |= 1u << local[v];
            conflict[i] |= covers;
            options[i].emplace_back(j, covers);
        }
    }
    unsigned size = 1u << n;
    std::vector<Cost> best(size, {0, 0});
    std::vector<int> pick(size);
    std::vector<unsigned> remove(size), packing(size);
    for (unsigned mask = 1; mask < size; ++mask) {
        int i = std::countr_zero(mask);
        unsigned take = packing[mask & ~conflict[i]] | (1u << i);
        unsigned skip = packing[mask & (mask - 1)];
        packing[mask] = std::popcount(take) >= std::popcount(skip) ? take : skip;
        best[mask] = {n + 1, 0};
        for (auto [j, covers] : options[i]) {
            Cost tail = best[mask & ~covers];
            Cost cost{tail.count + 1, tail.tie - targets[j].preference};
            if (cost < best[mask]) {
                best[mask] = cost;
                pick[mask] = j;
                remove[mask] = covers;
            }
        }
    }
    unsigned full = size - 1;
    for (unsigned mask = full; mask; mask &= ~remove[mask])
        save(exits, targets[pick[mask]].row);

    // Usually disjoint reply sets already witness the minimum. When
    // they do not, send the entire small component to the checker.
    if (best[full].count == std::popcount(packing[full])) {
        for (int i = 0; i < n; ++i)
            if (packing[full] & (1u << i)) proof.push_back({1, {group[i]}});
    } else {
        proof.push_back({best[full].count, group});
    }
}

void components() {
    std::vector<int> parent(demands.size()), local(demands.size());
    std::iota(parent.begin(), parent.end(), 0);
    auto root = [&](int i) {
        while (i != parent[i]) i = parent[i];
        return i;
    };
    for (auto &t : targets)
        for (int i : t.attacks) parent[root(i)] = root(t.attacks.front());
    std::map<int, std::vector<int>> groups;
    for (int i = 0; i < int(parent.size()); ++i) groups[root(i)].push_back(i);
    size_t largest = 0;
    for (auto &[id, g] : groups) {
        largest = std::max(largest, g.size());
        solve(g, local);
    }
    std::cerr << groups.size() << " components, largest " << largest << "\n";
}

// Retaining extra keys only makes a lower bound harder to certify.
// Request a filter check only for rejected keys shared by two rows.
void write(const std::string &path, int expected) {
    std::map<Key, int> rejected;
    for (auto &g : proof)
        for (int id : g.members)
            for (auto &[k, m] : demands[id].rejected) ++rejected[k];
    std::ofstream out(path);
    int total = 0, groups = 0;
    for (auto &g : proof) {
        out << g.cost << " " << g.members.size() << "\n";
        total += g.cost;
        groups += g.members.size() > 1;
        for (int id : g.members) {
            auto &d = demands[id];
            out << d.attack.path;
            for (auto &[k, m] : d.rejected)
                if (rejected.at(k) > 1) out << " " << m.text();
            out << "\n";
        }
    }
    out.close();
    if (!out || total != expected) throw std::runtime_error("Invalid certificate");
    std::cerr << proof.size() << " groups (" << groups << " nontrivial), " << total << " new keys\n";
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 5 || (std::string(argv[1]) != "material" && std::string(argv[1]) != "tactical" &&
                      std::string(argv[1]) != "queen" && std::string(argv[1]) != "queen-material" &&
                      std::string(argv[1]) != "legal"))
        throw std::runtime_error("Usage: cover material|tactical|legal|queen|queen-material BOOK.tsv SOLVED.tsv|- PROOF.txt");
    init();
    load(argv[2]);
    home.insert(orig.begin(), orig.end());
    if (std::string(argv[3]) != "-") solved(argv[3]);
    int known = int(exits.size());
    collect(argv[1]);
    components();
    write(argv[4], int(exits.size()) - known);
    output(home, "home");
    output(guard, "guard");
    output(exits, "exit");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
