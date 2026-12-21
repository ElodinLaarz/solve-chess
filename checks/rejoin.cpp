// Search a pool of earlier White turns for ways back into the opening.
// The pool is a set of candidate positions, never a list of assumptions.
// The only leaves we can borrow are retained requests at sufficient clocks.
#include "book.hpp"
#include <atomic>
#include <deque>
#include <thread>

namespace {
using Index = std::unordered_map<Key, int, Hash>;
struct Slot {
    Board board;
    int clock;
};
Index sources, candidates;
std::vector<Slot> roots, pool;
constexpr int unavailable = 1000;

// A negative result rules out a match. Look up the full key on every hit.
std::vector<bool> filter(1 << 23);
size_t bucket(Key k) {
    k.back() &= ~Mask(3 << 7);  // ignore White castling rights here
    return Hash{}(k) & (filter.size() - 1);
}

void loadLines(const std::string &file, bool requests) {
    std::ifstream in(file);
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        int n = 0;
        if (requests && (!(row >> n) || n < 0 || n >= 99))
            throw std::runtime_error("Bad clock");
        Board b = Board::initial();
        int t = 0;
        std::string word;
        while (row >> word) {
            Board next;
            if (!b.any([&](Move m, const Board &q) {
                    if (m.text() != word) return false;
                    next = q;
                    t = tick(b, m, t);
                    return true;
                })) throw std::runtime_error("Bad move in " + line);
            b = next;
            if (b.turn == white) {
                auto k = key(b);
                filter[bucket(k)] = true;
                if (candidates.emplace(k, int(pool.size())).second) pool.push_back({b, 0});
            }
        }
        if (!requests) continue;
        if (t != n || b.turn != black || !sources.emplace(key(b), int(roots.size())).second)
            throw std::runtime_error("Expected distinct Black turns with matching clocks");
        roots.push_back({b, n});
    }
    if (!in.eof() || roots.empty()) throw std::runtime_error("Missing input " + file);
}

// Only Reuse.hit can justify a transfer. For a position inside the
// pool we always play the proposed move on the board with actual rights.
template<class Visit>
void matches(const Board &b, const Index &index, Visit visit) {
    auto k = key(b);
    if (b.turn == white && !filter[bucket(k)]) return;
    bool ep = b.turn == black && (k.back() & 126);
    for (int remove = 0; remove <= int(ep); ++remove)
        for (int rights = 0; rights < 4; ++rights) {
            if (b.rights & rights) continue;
            auto v = k;
            v.back() |= Mask(rights << 7);
            if (remove) v.back() &= ~Mask(126);
            auto it = index.find(v);
            if (it != index.end() && visit(it->second)) return;
        }
}

// Propagate the clock needed at a successor backwards across a move.
// An arrival after a reset always needs a defense at zero.
int before(int n, bool reset) {
    if (n == 0) return 0;
    return (n == unavailable || reset) ? unavailable : n - 1;
}
struct Option {
    int id;
    enum { direct, quiet, reset } kind;

    int cost() const {
        int n = pool[id].clock;
        return kind == direct ? n : before(n, kind == reset);
    }
};
struct Attack {
    int external;
    bool reset;
    std::vector<Option> replies;
};
struct Test {
    int slot;
    std::vector<Attack> attacks;
};

int required(const Test &test) {
    int need = 0;
    for (const auto &a : test.attacks) {
        int cost = a.external;
        for (const auto &d : a.replies)
            cost = std::min(cost, d.cost());
        need = std::max(need, before(cost, a.reset));
        if (need == unavailable) break;
    }
    return need;
}

// Diagnose dependence on selected requests. Losing coverage rules out
// only this pool of candidate moves. It makes no claim about game value.
std::map<int,std::string> probes;
void readProbes(const std::string &file) {
    std::ifstream in(file);
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        int n;
        if (!(row >> n)) throw std::runtime_error("Bad probe row");
        auto it = sources.find(key(replay(row)));
        if (it != sources.end()) probes[it->second] = line;
    }
    if (!in.eof() || probes.empty()) throw std::runtime_error("No probes");
}

// A matching certifies a minimum only within this fixed clock graph.
// lost(ids) tests simultaneous omissions with all other sources available.
template<class Lost>
void minimize(Lost lost) {
    // Test every source alone against the full graph. A failed test
    // remains a failure after deleting other sources.
    std::vector<int> optional;
    for (int j = int(roots.size()) - 1; j >= 0; --j)
        if (!lost({j})) optional.push_back(j);

    // Greedy deletion gives a feasible upper bound. It need not give
    // a minimum. Keep it only if disjoint conflicts certify the cost.
    std::vector<int> dropped, kept;
    for (int j : optional) {
        dropped.push_back(j);
        if (lost(dropped)) {
            dropped.pop_back();
            kept.push_back(j);
        }
    }
    std::vector<int> partners = dropped, matched;
    for (int j : kept) {
        auto it = std::find_if(partners.begin(), partners.end(), [&](int k) {
            return lost({j, k}) != 0;
        });
        if (it == partners.end())
            throw std::runtime_error("No matching lower bound for this deletion order");
        std::cout << "pair " << j << ' ' << *it << '\n';
        matched.push_back(*it);
        partners.erase(it);
    }
    // Every minimum must choose exactly one member of each disjoint
    // pair. It cannot afford any optional request outside these pairs.
    // Test each partial choice against that relaxed condition.
    std::vector<int> chosen;
    auto enumerate = [&](auto &self, size_t i) -> void {
        if (lost(partners)) return;
        if (i == kept.size()) {
            std::cout << "choice";
            for (int j : chosen) std::cout << ' ' << j;
            std::cout << '\n';
            return;
        }
        for (auto [use, omit] : {std::pair{kept[i], matched[i]}, std::pair{matched[i], kept[i]}}) {
            partners.push_back(omit);
            chosen.push_back(use);
            self(self, i + 1);
            chosen.pop_back();
            partners.pop_back();
        }
    };
    enumerate(enumerate, 0);
    for (int j : dropped) std::cout << "omit " << j << '\n';
    std::cerr << roots.size() - optional.size() << " individually required, "
              << kept.size() << " disjoint pairs, " << dropped.size() << " omitted\n";
}

void measure(const std::vector<Test> &tests, const std::vector<int> &slots, bool minimum) {
    std::vector<std::vector<int>> parents(pool.size());
    for (int i = 0; i < int(tests.size()); ++i) {
        if (pool[tests[i].slot].clock == unavailable) continue;
        for (const auto &a : tests[i].attacks)
            for (const auto &d : a.replies)
                parents[d.id].push_back(i);
    }
    std::vector<int> starts;
    Board::initial().any([&](Move, const Board &p) {
        if (!p.any([&](Move d, const Board &q) {
            if (d.text() != "e7e5") return false;
            int id = candidates.at(key(q));
            if (pool[id].clock != 0) throw std::runtime_error("Incomplete starting book");
            starts.push_back(id);
            return true;
        })) throw std::runtime_error("Missing double push");
        return false;
    });
    if (starts.size() != 20) throw std::runtime_error("Missing first move");
    // Raising requirements can only affect ancestors. Restore just
    // the changed clocks before testing the next independent removal.
    std::vector<std::pair<int,int>> history;
    std::deque<int> pending;
    std::vector<bool> queued(tests.size());
    auto lost = [&](const std::vector<int> &targets) {
        auto raise = [&](int id, int n) {
            if (pool[id].clock >= n) return;
            history.emplace_back(id, pool[id].clock);
            pool[id].clock = n;
            for (int parent : parents[id]) {
                if (queued[parent]) continue;
                queued[parent] = true;
                pending.push_back(parent);
            }
        };
        for (int id : targets) raise(slots.at(id), unavailable);
        while (!pending.empty()) {
            const auto &t = tests[pending.front()];
            queued[pending.front()] = false;
            pending.pop_front();
            if (pool[t.slot].clock != unavailable) raise(t.slot, required(t));
            if (minimum && std::any_of(starts.begin(), starts.end(), [](int i) {
                return pool[i].clock != 0;
            })) break;
        }
        for (int i : pending) queued[i] = false;
        pending.clear();
        int count = std::count_if(starts.begin(), starts.end(), [](int i) {
            return pool[i].clock != 0;
        });
        for (auto it = history.rbegin(); it != history.rend(); ++it)
            pool[it->first].clock = it->second;
        history.clear();
        return count;
    };
    if (minimum) return minimize(lost);
    std::vector<int> all, redundant;
    for (auto &p : probes) all.push_back(p.first);
    std::cerr << "Withholding " << probes.size() << " together loses " << lost(all)
              << " first moves\n";
    std::map<int,int> counts;
    for (const auto &[id, line] : probes) {
        int count = lost({id});
        if (!count) redundant.push_back(id);
        ++counts[count];
        std::cout << count << '\t' << line << '\n';
    }
    for (auto [k, n] : counts)
        std::cerr << n << " individual removals affect " << k << " first moves\n";
    std::cerr << "Withholding " << redundant.size() << " individually avoidable targets together loses "
              << lost(redundant) << " first moves\n";
}

void solveClocks(bool minimum = false) {
    std::vector<Test> tests;
    int local = int(pool.size());
    // Treat each probe as a leaf whose clock we can change independently.
    std::vector<int> slots(roots.size(), -1);
    if (minimum || !probes.empty()) {
        pool.reserve(local + (minimum ? roots.size() : probes.size()));
        for (int j = 0; j < int(roots.size()); ++j) {
            if (!minimum && !probes.contains(j)) continue;
            slots[j] = int(pool.size());
            pool.push_back(roots[j]);
        }
    }
    for (int i = 0; i < local; ++i) {
        auto &s = pool[i];
        Test test{i, {}};
        bool lost = s.board.any([&](Move a, const Board &b) {
            if (mate(b)) return true;
            Attack attack{unavailable, tick(s.board, a, 0) == 0, {}};
            matches(b, sources, [&](int j) {
                if (slots[j] >= 0) {
                    // Direct reliance on a request spends no extra move.
                    attack.replies.push_back({slots[j], Option::direct});
                    return false;
                }
                attack.external = std::min(attack.external, roots[j].clock);
                return before(attack.external, attack.reset) == 0;
            });
            if (before(attack.external, attack.reset) == 0) return false;
            bool won = b.any([&](Move d, const Board &q) {
                if (mate(q)) return true;
                matches(q, candidates, [&](int id) {
                    attack.replies.push_back({id, tick(b, d, 0) == 0 ? Option::reset : Option::quiet});
                    return false;
                });
                return false;
            });
            if (won) return false;
            if (attack.replies.empty() && before(attack.external, attack.reset) == unavailable)
                return true;
            test.attacks.push_back(std::move(attack));
            return false;
        });
        if (lost) s.clock = unavailable;
        else if (!test.attacks.empty()) tests.push_back(std::move(test));
    }
    // A reply needs one option. A position needs every attack covered.
    // Start at clock zero and increase requirements until they stabilize.
    bool changed;
    do {
        changed = false;
        for (const auto &test : tests) {
            auto &s = pool[test.slot];
            if (s.clock == unavailable) continue;
            int need = required(test);
            if (s.clock < need) {
                s.clock = need;
                changed = true;
            }
        }
    } while (changed);
    if (minimum || !probes.empty()) measure(tests, slots, minimum);
    pool.resize(local);
    std::cerr << std::count_if(pool.begin(), pool.end(), [](auto &s) {
        return s.clock != unavailable;
    }) << " usable positions out of " << pool.size() << " candidates\n";
}

// A preference specifies a Black reply to try first. The clock search
// must still find an answer to every legal continuation.
std::unordered_map<Key, Move, Hash> preferred;

// Positions differing in White castling rights can suggest the same
// reply. Only matches() may transfer an answer between them.
Key layout(const Board &b) {
    auto k = key(b);
    k.back() &= ~Mask(3 << 7);
    return k;
}

void alternatives(const std::string &file, const std::string &output) {
    std::ifstream in(file);
    std::string line;
    // Keep the earliest clock among new requests only. A candidate
    // cannot lower an existing obligation or change its recorded path.
    Table extra;
    while (std::getline(in, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream reader(line);
        Row s{Board::initial(), 0, ""};
        std::string word;
        Board parent;
        Move choice{};
        while (reader >> word) {
            parent = s.b;
            if (!parent.any([&](Move d, const Board &q) {
                    if (d.text() != word) return false;
                    choice = d;
                    s = s.next(d, q);
                    return true;
                })) throw std::runtime_error("Illegal substitution");
        }
        if (s.b.turn != white || s.path.empty()) throw std::runtime_error("Expected Black reply");
        s.path.erase(0, 1); // Row.next inserts a leading space on the first move.
        auto [it, fresh] = preferred.emplace(layout(parent), choice);
        if (!fresh && it->second.text() != choice.text()) throw std::runtime_error("Conflicting substitution");
        auto k = key(s.b);
        filter[bucket(k)] = true;
        if (candidates.emplace(k, int(pool.size())).second) pool.push_back({s.b, 0});
        s.b.any([&](Move a, const Board &p) {
            if (!sources.contains(key(p))) save(extra, s.next(a, p));
            return false;
        });
    }
    if (!in.eof() || preferred.empty()) throw std::runtime_error("Expected alternatives");
    std::ofstream out(output);
    size_t count = roots.size();
    for (auto &[k, r] : extra) {
        bool covered = false;
        matches(r.b, sources, [&](int i) {
            return covered = roots[i].clock <= r.tick;
        });
        if (covered) continue;
        sources.emplace(k, int(roots.size()));
        roots.push_back({r.b, r.tick});
        out << r.tick << '\t' << r.path << '\n';
    }
    out.flush();
    if (!out) throw std::runtime_error("Write error");
    std::cerr << preferred.size() << " preferred replies, " << roots.size() - count << " new requests\n";
}

bool respond(const Board &p, int n, Move &reply, bool allowMate) {
    auto test = [&](Move d, const Board &q) {
        bool found = false;
        matches(q, candidates, [&](int i) {
            found = pool[i].clock != unavailable && pool[i].clock <= tick(p, d, n);
            return found;
        });
        if (!found && !(allowMate && mate(q))) return false;
        reply = d;
        return true;
    };
    if (!preferred.empty()) {
        auto it = preferred.find(layout(p));
        if (it != preferred.end() && p.any([&](Move d, const Board &q) {
            auto m = it->second;
            return d.from == m.from && d.to == m.to && d.promote == m.promote && test(d, q);
        })) return true;
    }
    return p.any(test);
}

struct Step {
    int root;
    size_t parent;
    Slot state;
};
struct Link {
    size_t parent;
    Move attack, reply;
};

void writePlan(bool opening) {
    size_t total = 0;
    std::vector<Move> plans(opening ? 0 : roots.size());
    std::vector<bool> remove(roots.size()), keep(roots.size());
    std::vector<std::vector<Link>> links(plans.size());
    std::deque<Step> todo;
    Index seen, played;
    // Expand each reached White turn at its earliest arrival. Revisit
    // on an improved clock, including arrivals through a capture.
    auto add = [&](int root, const Board &p, int n, Move d) {
        Board q = p;
        q.apply(d);
        int t = tick(p, d, n);
        size_t id = opening ? total++ : links[root].size();
        auto [it, fresh] = seen.emplace(key(q), t);
        if (!fresh && it->second <= t) return;
        it->second = t;
        todo.push_back({root, id, {q, t}});
    };
    if (opening) {
        Board::initial().any([&](Move a, const Board &p) {
            if (!p.any([&](Move d, const Board &) {
                if (d.text() != "e7e5") return false;
                std::cout << "root " << a.text() << '\n';
                add(0, p, 0, d); // the double push resets the clock
                return true;
            })) throw std::runtime_error("Missing double push");
            return false;
        });
    }
    for (int i = 0; i < int(plans.size()); ++i) {
        auto &r = roots[i];
        if (respond(r.board, r.clock, plans[i], false)) {
            remove[i] = true;
            add(i, r.board, r.clock, plans[i]);
        }
    }
    auto borrow = [&](const Board &p, int n) {
        bool paid = false;
        matches(p, sources, [&](int i) {
            if (remove[i] || roots[i].clock > n) return false;
            keep[i] = paid = true;
            return true;
        });
        return paid;
    };
    while (!todo.empty()) {
        auto x = todo.front();
        todo.pop_front();
        auto &s = x.state;
        s.board.any([&](Move a, const Board &p) {
            int n = tick(s.board, a, s.clock);
            if (!opening) {
                auto r = sources.find(key(p));
                if (r != sources.end() && remove[r->second] && roots[r->second].clock <= n)
                    return false;  // already has an explicit local reply
                if (borrow(p, n)) return false;
            }
            auto [it, fresh] = played.emplace(key(p), n);
            if (!fresh && it->second <= n) return false;
            it->second = n;
            Move d;
            // For a new book, try a local reply before asking for any outside help.
            if (!respond(p, n, d, true)) {
                if (opening && borrow(p, n)) return false;
                throw std::runtime_error("Uncovered attack");
            }
            if (opening)
                std::cout << "link " << x.parent << ' ' << a.text() << ' ' << d.text() << '\n';
            else links[x.root].push_back({x.parent, a, d});
            add(x.root, p, n, d);
            return false;
        });
    }
    for (size_t i = 0; i < plans.size(); ++i) {
        if (!remove[i]) continue;
        std::cout << "reply " << i << ' ' << plans[i].text() << '\n';
        for (const auto &l : links[i])
            std::cout << "link " << total + l.parent << ' ' << l.attack.text()
                      << ' ' << l.reply.text() << '\n';
        total += 1 + links[i].size();
    }
    for (size_t i = 0; i < roots.size(); ++i)
        if (keep[i]) std::cout << "keep " << i << '\n';
    std::cerr << std::count(remove.begin(), remove.end(), true) << " returns, "
              << total << " replies, " << std::count(keep.begin(), keep.end(), true)
              << " providers\n";
}

// A new reply may itself help answer the last escape from a different
// reply. Keep candidates with at most one missing continuation, then
// let solveClocks test the expanded pool together. This pass proves nothing.
void expand(const std::string &file, int jobs) {
    std::vector<bool> present(1 << 24);
    auto hash = [&](Key k) {
        k.back() = 0;
        return Hash{}(k) & (present.size() - 1);
    };
    for (const auto &s : roots) present[hash(key(s.board))] = true;
    std::vector<std::vector<Move>> proposals(roots.size());
    std::atomic<size_t> cursor{0};
    auto work = [&]() {
        for (;;) {
            size_t i = cursor++;
            if (i >= roots.size()) return;
            const auto &s = roots[i];
            s.board.any([&](Move m, const Board &q) {
                int n = tick(s.board, m, s.clock);
                int missing = 0;
                bool reject = q.any([&](Move a, const Board &p) {
                    int t = tick(q, a, n);
                    if (mate(p)) return true;
                    bool paid = false;
                    if (present[hash(key(p))])
                        matches(p, sources, [&](int j) { return paid = roots[j].clock <= t; });
                    Move d;
                    if (paid || respond(p, t, d, true)) return false;
                    return ++missing > 1;
                });
                if (!reject) proposals[i].push_back(m);
                return false;
            });
        }
    };
    std::vector<std::thread> workers;
    for (int i = 0; i < jobs; ++i) workers.emplace_back(work);
    for (auto &t : workers) t.join();

    std::ifstream in(file);
    std::string row;
    std::vector<std::string> paths;
    for (const auto &moves : proposals) {
        if (!std::getline(in, row)) throw std::runtime_error("Missing request");
        if (!row.empty() && row.back() == '\r') row.pop_back();
        for (auto m : moves)
            paths.push_back(row.substr(row.find('\t') + 1) + " " + m.text());
    }
    std::sort(paths.begin(), paths.end());
    for (auto &path : paths) std::cout << path << '\n';
}
} // namespace

int main(int argc, char **argv) try {
    bool change = argc > 1 && std::string(argv[1]) == "--prefer";
    bool opening = change || (argc > 1 && std::string(argv[1]) == "--opening");
    bool minimum = argc > 1 && std::string(argv[1]) == "--minimum";
    bool probe = argc > 1 && std::string(argv[1]) == "--probe";
    bool widen = argc > 1 && std::string(argv[1]) == "--expand";
    int first = opening || probe || widen || minimum ? 2 : 1;
    int args = first + 2 + int(probe || widen) + (change ? 2 : 0);
    if (argc != args && !(opening && !change && argc == 5))
        throw std::runtime_error("Usage: rejoin REQUESTS PATHS | --opening REQUESTS PATHS [OMIT] | "
                                 "--prefer REQUESTS PATHS REPLIES NEW_REQUESTS | "
                                 "--probe REQUESTS PATHS SUBSET | --minimum REQUESTS PATHS | --expand REQUESTS PATHS JOBS");
    init();
    loadLines(argv[first], true);
    loadLines(argv[first + 1], false);
    if (change) alternatives(argv[4], argv[5]);
    if (probe) readProbes(argv[4]);
    if (opening && argc == 5) {
        readProbes(argv[4]);
        for (const auto &p : probes) sources.erase(key(roots[p.first].board));
        probes.clear();
    }
    solveClocks(minimum);
    if (widen) {
        int jobs = std::stoi(argv[4]);
        if (jobs < 1 || jobs > 32) throw std::runtime_error("Expected 1 to 32 jobs");
        expand(argv[2], jobs);
    } else if (!probe && !minimum) writePlan(opening);
    if (!std::cout) throw std::runtime_error("Incomplete output");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
