// Search for replies that lead to the same fourth attacks. This proposes
// a book. Lean independently checks every legal move and both histories.
#include "book.hpp"

namespace {
bool can_close(const Row &r) {
    return r.b.any([&](Move m, const Board &q) {
        if (guard.contains(key(q))) return true;
        if (mate(q)) {
            save(guard, r.next(m, q));
            return true;
        }
        return false;
    });
}
std::map<Key, int> ids;
struct Candidate {
    Row row;
    std::vector<int> children;
    int score;
    Move m;
};
std::vector<std::vector<Candidate>> groups;
std::vector<int> use, degree, selected;
// In the wider search, prefer at least four legal moves unless a
// known counterattack or immediate mate already settles the position.
int min_replies = 1;
bool works(const Board &q) {
    return !q.any([&](Move, const Board &a) {
        int count = 0;
        bool good = false;
        return !a.any([&](Move, const Board &r) {
            ++count;
            if (guard.contains(key(r)) || mate(r)) return true;
            if (!good) good = balanced(r);
            return count >= min_replies && good;
        });
    });
}
struct Second {
    Row row;
    std::vector<int> next;
    int rank;
};
struct Cover {
    std::vector<Second> choices;
    int active = 0;
};
std::vector<Cover> opening;
std::map<Key, int> third_index;
std::vector<int> needed;
Table root;
int attack_count = 0;
// Each third attack needs a reply. Intern its possible fourth attacks
// across every candidate reply so that sharing has a measured cost.
void fill() {
    for (auto &[k, r] : attacks(home, 2)) {
        if (can_close(r)) continue;
        std::vector<Candidate> cs;
        r.b.any([&](Move m, const Board &q) {
            if (!balanced(q)) return false;
            Candidate c{r.next(m, q), {}, orig.contains(key(q)) ? -1 : eval(m, q), m};
            q.any([&](Move, const Board &a) {
                auto [it, isnew] = ids.emplace(key(a), int(ids.size()));
                c.children.push_back(it->second);
                return false;
            });
            cs.push_back(c);
            return false;
        });
        if (cs.empty()) throw std::runtime_error("no choice " + r.path);
        third_index[k] = int(groups.size());
        groups.push_back(std::move(cs));
    }
    std::cerr << groups.size() << " groups with " << ids.size() << " attacks\n";
    use.assign(ids.size(), 0);
    degree = use;
    ids.clear();
    for (auto &g : groups)
        for (auto &c : g)
            for (int i : c.children)
                ++degree[i];
    selected.assign(groups.size(), -1);
    needed.assign(groups.size(), 0);
    for (auto &g : opening)
        for (auto &c : g.choices) {
            c.row.b.any([&](Move, const Board &q) {
                auto it = third_index.find(key(q));
                if (it != third_index.end()) c.next.push_back(it->second);
                return false;
            });
        }
}
std::set<std::string> ok;
// Track how many selected third replies expose each fourth attack.
void incr(int i, int j, int dx) {
    for (int id : groups.at(i).at(j).children) {
        if (use[id] == 0) ++attack_count;
        use[id] += dx;
        if (use[id] == 0) --attack_count;
    }
}
// Seed the search with old replies and favor attacks that other lines
// could share. Later passes count only attacks added to the union.
// Lazily exclude a candidate if its fourth replies cannot be completed.
int pick(int i, bool initial) {
    auto &g = groups[i];
    for (;;) {
        int best = 100000000, win = -1;
        for (int j = 0; j < int(g.size()); ++j) {
            auto &c = g[j];
            if (c.score >= 1000) continue;
            int value = c.score;
            if (initial && c.score >= 0) value += 15000000;
            for (int id : c.children)
                if (use[id] == 0) value += initial ? 100000 / std::max(1, degree[id]) : 100000;
            if (value < best) {
                best = value;
                win = j;
            }
        }
        if (win < 0) throw std::runtime_error("no valid choice");
        if (!ok.contains(g[win].row.path)) {
            if (!works(g[win].row.b)) {
                g[win].score = 1000;
                continue;
            }
            ok.insert(g[win].row.path);
        }
        return win;
    }
}
void activate(Second &s, bool initial = false) {
    for (int i : s.next)
        if (++needed[i] == 1) {
            selected[i] = pick(i, initial);
            incr(i, selected[i], 1);
        }
}
void deactivate(Second &s) {
    for (int i : s.next)
        if (--needed[i] == 0) incr(i, selected[i], -1);
}
// Try a change on move two along with new replies to its third attacks.
// Keep old answers for attacks still required by another second reply.
void improve(Cover &c) {
    int cost = attack_count, win = -1;
    auto &prior = c.choices.at(c.active);
    std::vector<int> backup;
    for (int i : prior.next)
        backup.push_back(selected[i]);
    deactivate(prior);
    for (int j = 0; j < int(c.choices.size()); ++j) {
        auto &alt = c.choices[j];
        activate(alt);
        if (attack_count < cost) {
            cost = attack_count;
            win = j;
        }
        deactivate(alt);
    }
    if (win != -1) {
        c.active = win;
        activate(c.choices[win]);
    } else {
        for (int j = 0; j < int(prior.next.size()); ++j) {
            int i = prior.next[j];
            if (++needed[i] == 1) {
                selected[i] = backup[j];
                incr(i, selected[i], 1);
            }
        }
    }
    if (attack_count != cost) throw std::runtime_error("bad cost");
}
// Fixed traversal and tie breaking make the output reproducible. A local
// minimum in the number of attacks need not minimize the number of exits.
void optimize() {
    std::vector<int> order(groups.size());
    std::iota(order.begin(), order.end(), 0);
    for (auto &c : opening)
        activate(c.choices[0], true);
    for (int j = 0; j < 14; ++j) {
        std::reverse(order.begin(), order.end());
        for (int i : order)
            if (needed[i]) {
                incr(i, selected[i], -1);
                selected[i] = pick(i, false);
                incr(i, selected[i], 1);
            }
        if (j >= 3 && j <= 10)
            for (auto &c : opening)
                improve(c);
        std::cerr << attack_count << " distinct attacks\n";
    }
    home = root;
    for (auto &c : opening)
        save(home, c.choices[c.active].row);
    for (auto &[k, r] : attacks(home, 2)) {
        if (can_close(r)) continue;
        int i = third_index.at(k);
        auto &c = groups[i].at(selected[i]);
        save(home, r.next(c.m, c.row.b));
    }
}
// After selecting the internal rows, return to them whenever possible.
// Otherwise prefer a shared exit and then an exit from the old book.
void finish() {
    int num = 0;
    for (auto &[k, r] : attacks(home, 3)) {
        if (can_close(r)) continue;
        int best = 10000;
        Row selected;
        bool back = r.b.any([&](Move m, const Board &q) {
            Row row = r.next(m, q);
            if (hit(home, row) || hit(exits, row)) return true;
            if (home.contains(key(q)) || exits.contains(key(q))) return false;
            int cost = old.contains(key(q)) ? 0 : 100 + eval(m, q);
            if (cost < best && balanced(q)) {
                best = cost;
                selected = row;
            }
            return false;
        });
        if (back) continue;
        if (best == 10000) throw std::runtime_error("missing reply " + r.path);
        if (best > 0) ++num;
        save(exits, selected);
    }
    std::cerr << home.size() << " home, " << guard.size() << " guards and " << exits.size()
              << " exits (" << num << " new)\n";
    output(home, "home");
    output(guard, "guard");
    output(exits, "exit");
}
bool good_second(const Board &q) {
    return balanced(q) && !q.any([&](Move, const Board &a) {
        return !a.any([&](Move, const Board &r) {
            return guard.contains(key(r)) || mate(r) || (balanced(r) && works(r));
        });
    });
}
// Try the bishop first, original replies, checks and captures. If none
// works, search all other legal moves for a feasible alternative.
void second() {
    for (auto &[k, r] : home)
        if (r.plies() == 2) save(root, r);
    Table trial = root;
    for (auto &[k, r] : attacks(root, 1)) {
        if (can_close(r)) continue;
        Cover c;
        r.b.any([&](Move m, const Board &q) {
            bool common = home.contains(key(q));
            if (!common && m.text() != "f8b4" && !q.check() && !r.b.at(m.to)) return false;
            if (!good_second(q)) return false;
            Row row = r.next(m, q);
            int score = m.text() == "f8b4" ? 0 : common ? 1 : 2;
            c.choices.push_back({row, {}, score});
            save(trial, row);
            return false;
        });
        if (c.choices.empty())
            r.b.any([&](Move m, const Board &q) {
                if (!good_second(q)) return false;
                Row row = r.next(m, q);
                c.choices.push_back({row, {}, 3});
                save(trial, row);
                return true;
            });
        if (c.choices.empty()) throw std::runtime_error("no early move " + r.path);
        std::stable_sort(c.choices.begin(), c.choices.end(),
                         [](const Second &a, const Second &b) { return a.rank < b.rank; });
        opening.push_back(std::move(c));
    }
    home = trial;
    std::cerr << home.size() << " early rows\n";
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 3 || (std::string(argv[1]) != "compact" && std::string(argv[1]) != "wide"))
        throw std::runtime_error("Usage: optimize compact|wide GUARDED.tsv");
    min_replies = std::string(argv[1]) == "compact" ? 1 : 4;
    init();
    load(argv[2]);
    second();
    fill();
    optimize();
    finish();
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
