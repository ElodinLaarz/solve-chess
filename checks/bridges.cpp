// Search for paths back to the pending opening requests. The output
// contains only move sequences and indices. Lean verifies the reduction.
#include "book.hpp"
#include <atomic>
#include <deque>
#include <thread>

namespace {
std::vector<Row> rows;
std::unordered_map<Key, size_t, Hash> indexOf;
std::atomic<size_t> cursor{0};

// A miss rules out this piece placement. A hit still requires a full key
// lookup, including the turn, castling and effective en passant rights.
std::vector<bool> boardFilter(1 << 24);
size_t bucket(Key k) {
    k.back() = 0;
    return Hash{}(k) & (boardFilter.size() - 1);
}

// Keep Black rights fixed. Add White rights or remove a Black option.
template<typename Test>
bool match(const Board &b, Test test) {
    const Key k = key(b);
    const int rights = ~b.rights & 3;
    for (int ep = 0; ep <= int(bool(k.back() & 126)); ++ep) {
        for (int mask = 0; mask <= rights; ++mask) {
            if (mask & ~rights) continue;
            Key g = k;
            g.back() |= 128 * mask;
            if (ep) g.back() &= ~Mask(126);
            if (test(g)) return true;
        }
    }
    return false;
}

bool pay(const Board &b, int clock) {
    if (!boardFilter[bucket(key(b))]) return false;
    return match(b, [&](const Key &g) {
        auto j = indexOf.find(g);
        return j != indexOf.end() && rows[j->second].tick <= clock;
    });
}

using Paths = std::vector<std::vector<Move>>;
struct Plan {
    std::vector<Move> path;
    Paths paths;
    int fuel = 0;
    std::vector<Key> prev;
    bool solve(const Board &b, int n, int depth, int quietMask) {
        if (!depth || fuel <= 0) return false;
        return b.any([&](Move m, const Board &q) {
            if (--fuel < 0) return false;
            const int t = tick(b, m, n);
            const size_t mark = paths.size();
            path.push_back(m);
            const auto k = key(q);
            const bool back = std::find(prev.begin(), prev.end(), k) != prev.end();
            prev.push_back(k);
            bool bad = !back && q.any([&](Move w, const Board &s) {
                const int next = tick(q, w, t);
                if (pay(s, next)) return false;
                path.push_back(w);
                bool ok = solve(s, next, depth - 1, quietMask >> 1);
                path.pop_back();
                return !ok;
            });
            prev.pop_back();
            if (bad) {
                paths.resize(mark);
            } else if (paths.size() == mark) paths.push_back(path);
            path.pop_back();
            return !bad;
        }, !(quietMask & 1));
    }
};
std::vector<Paths> plans;
void work() {
    for (;;) {
        size_t i = cursor++;
        if (i >= rows.size()) return;
        // Bit j allows a non-check on defensive move j + 1.
        // Search limits abandon a candidate without classifying it.
        struct Limit { int fuel, depth, quietMask; };
        for (Limit limit : {Limit{2200, 8, 1}, {1200, 6, 2}, {1600, 6, 4}, {1600, 2, 3}}) {
            Plan p;
            p.fuel = limit.fuel;
            if (p.solve(rows[i].b, rows[i].tick, limit.depth, limit.quietMask)) {
                plans[i] = std::move(p.paths);
                break;
            }
        }
    }
}

// A return can use a row we are also removing. At the exact key we
// just link the two replies. With changed castling or en passant rights,
// play the proposed continuation on the actual board. Only unchanged,
// retained providers may appear as external assumptions in the proof.
struct Choice {
    Move move;
    int clock;
};
std::unordered_map<Key, Choice, Hash> choices;
std::unordered_map<Key, int, Hash> seen;
std::vector<bool> keep;

void collect() {
    for (size_t i = 0; i < rows.size(); ++i) {
        for (const auto &path : plans[i]) {
            Board b = rows[i].b;
            int n = rows[i].tick;
            for (Move m : path) {
                if (b.turn == black) {
                    auto [it, fresh] = choices.emplace(key(b), Choice{m, n});
                    if (!fresh && n < it->second.clock) it->second = {m, n};
                }
                n = tick(b, m, n);
                b.apply(m);
            }
        }
    }
}

// Expand in breadth-first order to avoid following a long cycle before
// discovering the short path to a transposition. Check the reply again
// whenever the same position is reached at an earlier clock.
struct Branch {
    size_t root;
    Board board;
    int clock;
    std::vector<Move> path;
};
std::deque<Branch> todo;
std::vector<std::string> outputRows;

void follow(Branch &x) {
    const Board &b = x.board;
    const int n = x.clock;
    const Key k = key(b);
    if (!x.path.empty()) {
        auto j = indexOf.find(k);
        if (j != indexOf.end() && rows[j->second].tick <= n) {
            if (plans[j->second].empty()) keep[j->second] = true;
            return;
        }
        auto [it, fresh] = seen.emplace(k, n);
        if (!fresh && it->second <= n) return;
        it->second = n;
    }
    Move d{};
    bool paid = false;
    bool found = match(b, [&](const Key &g) {
        auto j = indexOf.find(g);
        if (j != indexOf.end() && rows[j->second].tick <= n && plans[j->second].empty()) {
            keep[j->second] = true;
            paid = true;
            return true;
        }
        auto it = choices.find(g);
        if (it == choices.end() || it->second.clock > n) return false;
        d = it->second.move;
        return true;
    });
    if (!found) throw std::runtime_error("Uncovered continuation");
    if (paid) return;
    auto &out = outputRows[x.root];
    if (x.path.empty()) out = "reply " + std::to_string(x.root) + " " + d.text() + "\n";
    else {
        x.path.push_back(d);
        out += "via";
        for (Move m : x.path) out += " " + m.text();
        out += "\n";
    }
    const int t = tick(b, d, n);
    Board q = b;
    q.apply(d);
    q.any([&](Move w, const Board &s) {
        x.path.push_back(w);
        todo.push_back({x.root, s, tick(q, w, t), x.path});
        x.path.pop_back();
        return false;
    });
}

void write() {
    keep.resize(rows.size());
    outputRows.resize(rows.size());
    collect();
    for (size_t i = 0; i < rows.size(); ++i)
        if (!plans[i].empty()) todo.push_back({i, rows[i].b, rows[i].tick, {}});
    std::cerr << todo.size() << " returns, " << choices.size() << " proposed replies\n";
    while (!todo.empty()) {
        follow(todo.front());
        todo.pop_front();
    }
    for (const auto &s : outputRows) std::cout << s;
    for (size_t i = 0; i < rows.size(); ++i)
        if (keep[i]) std::cout << "keep " << i << "\n";
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: bridges INPUT JOBS");
    int jobs = std::stoi(argv[2]);
    if (jobs < 1 || jobs > 64 || std::to_string(jobs) != argv[2])
        throw std::runtime_error("Expected 1 to 64 workers");
    init();
    std::ifstream input(argv[1]);
    std::string line;
    while (std::getline(input, line)) {
        std::istringstream in(line);
        int n;
        if (!(in >> n) || n < 0 || n >= 99) throw std::runtime_error("Invalid clock");
        Board b = replay(in);
        if (b.turn != black || !indexOf.emplace(key(b), rows.size()).second)
            throw std::runtime_error("Expected distinct Black turns");
        boardFilter[bucket(key(b))] = true;
        rows.push_back({b, n, {}});
    }
    if (rows.empty() || !input.eof()) throw std::runtime_error("Incomplete input");
    plans.resize(rows.size());
    std::vector<std::thread> workers;
    for (int i = 0; i < jobs; ++i) workers.emplace_back(work);
    for (auto &t : workers) t.join();
    write();
    if (!std::cout) throw std::runtime_error("Incomplete output");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
