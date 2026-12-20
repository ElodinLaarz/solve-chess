// Reduce the continuation requests by sharing the position after an
// attack. This is a search for a sufficient set, without optimality
// claims. The separate Lean checker trusts neither this graph nor the
// order in which requests were removed.
#include "book.hpp"

#include <random>
#include <unordered_map>

namespace {
struct Hash {
    size_t operator()(const Key &k) const {
        Mask h = 31;
        for (auto x : k) h = std::rotl(h ^ x, 13) * 0xff51afd7ed558ccdULL;
        return h;
    }
};
struct Node {
    Row row;
    bool request;
    bool active = true;
    std::vector<int> attacks;
    std::vector<int> replies;
    std::vector<int> shared;
};
struct Attack {
    int parent;
    int ways;
};
struct Source {
    int index;
    Move move;
    int clock;
};

std::vector<Node> nodes;
std::vector<Attack> attacksOf;
std::unordered_map<Key, int, Hash> indexByKey;
std::unordered_map<Key, std::vector<Source>, Hash> sources;
int firstGuard, firstExit, firstExtra;

int tick(const Board &b, Move m, int n) {
    return b.at(m.from) == pawn || b.at(m.to) ? 0 : n + 1;
}

int findRow(const Board &b, int k) {
    auto p = indexByKey.find(key(b));
    if (p == indexByKey.end() || nodes[p->second].row.tick > k) return -1;
    return p->second;
}

void add(const Table &t, bool required) {
    for (auto &[k,r] : t) {
        int i = int(nodes.size());
        if (!indexByKey.emplace(k, i).second) throw std::runtime_error("Duplicate key");
        nodes.push_back({r, required, true, {}, {}, {}});
        if (required) r.b.any([&](Move m, const Board &q) {
            sources[key(q)].push_back({i, m, tick(r.b, m, r.tick)});
            return false;
        });
    }
}

const Source *source(const Board &p, int k) {
    auto it = sources.find(key(p));
    if (it == sources.end()) return nullptr;
    const Source *best = nullptr;
    for (auto &s : it->second)
        if (nodes[s.index].request && s.clock <= k && (!best || best->clock > s.clock))
            best = &s;
    return best;
}

bool returns(const Board &p, int k) {
    return p.any([&](Move d, const Board &q) {
        int i = findRow(q, tick(p, d, k));
        return (i >= 0 && nodes[i].active) || mate(q);
    });
}

// Additional intermediate rows can help only if *all* moves from
// them are answered. Never turn one into a new assumption.
void alternatives() {
    Table extra;
    for (int i = 0; i < firstGuard; ++i) {
        auto &r = nodes[i].row;
        r.b.any([&](Move a, const Board &p) {
            int k = tick(r.b, a, r.tick);
            return p.any([&](Move d, const Board &q) {
                if (indexByKey.contains(key(q)) || mate(q)) return false;
                int j = tick(p, d, k);
                bool fails = q.any([&](Move m, const Board &t) {
                    int clock = tick(q, m, j);
                    return !source(t, clock) && !returns(t, clock);
                });
                if (!fails) save(extra, r.next(a, p).next(d, q));
                return false;
            });
        });
    }
    add(extra, false);
}

void build() {
    for (int i = 0; i < int(nodes.size()); ++i) {
        // Guards and solved exits can stay. Lean separately verifies
        // every guard and checks the supplied bound on every solved exit.
        if (firstGuard <= i && i < firstExit) continue;
        auto &r = nodes[i].row;
        r.b.any([&](Move a, const Board &p) {
            int k = tick(r.b, a, r.tick), id = int(attacksOf.size());
            nodes[i].attacks.push_back(id);
            auto &attack = attacksOf.emplace_back(Attack{i, 0});
            p.any([&](Move d, const Board &q) {
                int t = findRow(q, tick(p, d, k));
                if (mate(q)) ++attack.ways;
                else if (t >= 0) {
                    ++attack.ways;
                    nodes[t].replies.push_back(id);
                }
                return false;
            });
            auto it = sources.find(key(p));
            if (it != sources.end()) for (auto &s : it->second) {
                if (s.clock <= k) {
                    ++attack.ways;
                    nodes[s.index].shared.push_back(id);
                }
            }
            if (!attack.ways) throw std::runtime_error("Uncovered attack at " + r.path);
            return false;
        });
    }
}

// Removing an assumption costs all its shared answers immediately.
// Its own position can still be used if every attack has an answer.
// Losing the last answer to an attack disables its parent recursively.
std::vector<int> lost;
bool disable(int i, bool fixed) {
    auto &n = nodes[i];
    if (!n.active || n.request) return true;
    if (n.row.plies() == 2 || (fixed && i < firstExtra)) return false;
    lost.push_back(i);
    n.active = false;
    for (int j : n.replies) --attacksOf[j].ways;
    for (int j : n.replies)
        if (!attacksOf[j].ways && !disable(attacksOf[j].parent, fixed)) return false;
    return true;
}

bool attempt(int i, bool fixed) {
    auto &n = nodes[i];
    lost.clear();
    n.request = false;
    for (int j : n.shared) --attacksOf[j].ways;
    bool ok = true;
    for (int j : n.shared)
        if (!attacksOf[j].ways && !disable(attacksOf[j].parent, fixed)) {
            ok = false;
            break;
        }
    if (ok) for (int j : n.attacks)
        if (!attacksOf[j].ways && !disable(i, fixed)) {
            ok = false;
            break;
        }
    if (ok) return true;
    n.request = true;
    for (int j : n.shared) ++attacksOf[j].ways;
    for (int t : lost) {
        nodes[t].active = true;
        for (int j : nodes[t].replies) ++attacksOf[j].ways;
    }
    return false;
}

void write(const std::string &path) {
    std::ofstream out(path);
    std::map<Key, Source> used;
    int derived = 0, skipped = 0, earlier = 0, added = 0;
    for (int i = 0; i < int(nodes.size()); ++i) {
        auto &n = nodes[i];
        auto &r = n.row;
        if (!n.active) {
            if (i < firstExtra) {
                if (i < firstExit) ++earlier;
                else ++skipped;
                out << "skip\t" << r.path << "\n";
            }
            continue;
        }
        if (n.request || (firstGuard <= i && i < firstExit)) continue;
        if (i >= firstExtra) {
            ++added;
            out << "add\t" << r.tick << "\t" << r.path << "\n";
        } else if (i >= firstExit) {
            ++derived;
            out << "derive\t" << r.path << "\n";
        }
        r.b.any([&](Move a, const Board &p) {
            int k = tick(r.b, a, r.tick);
            if (!returns(p, k)) {
                auto s = source(p, k);
                if (!s) throw std::runtime_error("No source after " + r.path + " " + a.text());
                used.emplace(key(p), *s);
            }
            return false;
        });
    }
    for (auto &[k,s] : used)
        out << "use\t" << s.move.text() << "\t" << nodes[s.index].row.path << "\n";
    out.close();
    if (!out) throw std::runtime_error("Cannot write " + path);
    std::cerr << path << ": " << firstExtra - firstExit - derived - skipped
              << " left, " << derived << " derived, " << skipped << " exits and " << earlier
              << " earlier rows bypassed, " << added << " added, " << used.size() << " links\n";
}

void reduce(const std::string &path, bool fixed) {
    auto original = attacksOf;
    int best = -1;
    std::vector<bool> active, required;
    for (int pass = 0; pass < (fixed ? 1 : 16); ++pass) {
        attacksOf = original;
        std::vector<int> order;
        std::vector<std::pair<int, unsigned>> score(nodes.size());
        std::mt19937 rng(pass);
        for (int i = 0; i < int(nodes.size()); ++i) {
            nodes[i].active = true;
            nodes[i].request = firstExit <= i && i < firstExtra;
            if (!nodes[i].request) continue;
            order.push_back(i);
            // Prefer removing a row that supplies few shared answers
            // to early attacks. Try several deterministic tie breaks.
            int weight = 0;
            for (int j : nodes[i].shared)
                if (attacksOf[j].parent < firstGuard) weight += 100 / attacksOf[j].ways;
            score[i] = {weight, unsigned(rng())};
        }
        if (pass == 1) std::reverse(order.begin(), order.end());
        else if (pass > 1)
            std::sort(order.begin(), order.end(), [&](int i, int j) {
                return score[i] != score[j] ? score[i] < score[j] : i < j;
            });
        int gain = 0;
        for (int i : order) if (attempt(i, fixed)) ++gain;
        if (gain <= best) continue;
        best = gain;
        // A helper without any dependent attack can be left out.
        for (int i = firstExtra; i < int(nodes.size()); ++i) {
            if (!nodes[i].active) continue;
            bool needed = false;
            for (int j : nodes[i].replies) {
                auto &a = attacksOf[j];
                auto &p = nodes[a.parent];
                if (a.ways == 1 && p.active && !p.request) needed = true;
            }
            if (!needed && !disable(i, fixed)) throw std::runtime_error("Invalid removal");
        }
        active.clear();
        required.clear();
        for (auto &n : nodes) {
            active.push_back(n.active);
            required.push_back(n.request);
        }
    }
    for (int i = 0; i < int(nodes.size()); ++i) {
        nodes[i].active = active[i];
        nodes[i].request = required[i];
    }
    attacksOf = original;
    write(path);
}

void solved(const std::string &file) {
    std::ifstream in(file);
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        std::string color, stage;
        int clock;
        if (!(row >> color >> stage >> clock) || color != "White" || stage != "exit")
            throw std::runtime_error("Invalid solved row");
        auto k = key(replay(row));
        auto it = old.find(k);
        if (it == old.end() || it->second.tick != clock)
            throw std::runtime_error("Solved row missing or wrong clock");
        save(exits, it->second);
        old.erase(it);
    }
    if (!in.eof()) throw std::runtime_error("Cannot read " + file);
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 5) throw std::runtime_error("Usage: share BOOK SOLVED FIXED.plan REVISED.plan");
    init();
    load(argv[1]);
    solved(argv[2]);
    for (auto &[k,r] : guard) r.tick = 0;
    add(home, false);
    add(orig, false);
    firstGuard = int(nodes.size());
    add(guard, false);
    add(exits, false);
    firstExit = int(nodes.size());
    add(old, true);
    firstExtra = int(nodes.size());
    alternatives();
    build();
    reduce(argv[3], true);
    reduce(argv[4], false);
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
