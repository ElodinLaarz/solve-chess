// Shared representation for the opening searches. Lean checks the
// exported books independently, including the clocks and both histories.
#pragma once

#include "board.hpp"

#include <array>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>

namespace {
// With known piece masks and White's squares, all other pieces are Black.
// Only an en passant target that supports a legal capture distinguishes keys.
using Key = std::array<Mask, 8>;
Key key(const Board &b) {
    int ep = b.ep;
    if (ep >= 0 && !b.any([&](Move m, const Board &) { return m.to == ep && b.at(m.from) == pawn; }))
        ep = -1;
    return {b.side[white], b.piece[1], b.piece[2], b.piece[3],
            b.piece[4],    b.piece[5], b.piece[6], Mask(b.rights * 128 + (ep + 1) * 2 + b.turn)};
}
struct Hash {
    size_t operator()(const Key &k) const {
        Mask h = 31;
        for (auto x : k) h = std::rotl(h ^ x, 13) * 0xff51afd7ed558ccdULL;
        return h;
    }
};
int tick(const Board &b, Move m, int n) {
    return b.at(m.from) == pawn || b.at(m.to) ? 0 : n + 1;
}

struct Row {
    Board b;
    int tick;
    std::string path;
    int plies() const { return 1 + int(std::count(path.begin(), path.end(), ' ')); }
    Row next(Move m, const Board &q) const {
        return {q, ::tick(b, m, tick), path + " " + m.text()};
    }
};
using Table = std::map<Key, Row>;
Table guard, home, exits, old, orig;
void save(Table &t, const Row &r) {
    auto [p, n] = t.emplace(key(r.b), r);
    if (!n && p->second.tick > r.tick) p->second = r;
}
inline void output(const Table &t, std::string type) {
    for (auto &[k, r] : t)
        std::cout << "White\t" << type << "\t" << r.tick << "\t" << r.path << "\n";
}
inline void load(const std::string &file) {
    std::ifstream f(file);
    std::string line, stage, who;
    int clock;
    while (std::getline(f, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream in(line);
        if (!(in >> who >> stage >> clock) || who != "White" || clock < 0 ||
            (stage != "home" && stage != "exit" && stage != "guard") ||
            std::count(line.begin(), line.end(), '\t') != 3)
            throw std::runtime_error("Invalid input row " + line);
        std::string path = line.substr(line.rfind('\t') + 1);
        Row r{replay(in), clock, path};
        if (stage == "home" && r.plies() != 2 && r.plies() != 4 && r.plies() != 6)
            throw std::runtime_error("Invalid home stage " + line);
        if (stage == "home" && r.plies() <= 4) save(home, r);
        if (stage == "home" && r.plies() == 6) save(orig, r);
        if (stage == "guard") save(guard, r);
        if (stage == "exit") save(old, r);
    }
    if (!f.eof() || home.empty() || orig.empty() || guard.empty() || old.empty())
        throw std::runtime_error("Missing guarded opening data");
}
// This heuristic includes possible immediate recaptures. The independent
// Python replay checks the material filter on every exported exit.
constexpr int price[] = {0, 1, 3, 3, 5, 9, 0};
inline bool balanced(const Board &b) {
    int net = 0;
    for (int i = 1; i <= 5; i++)
        net += price[i] *
               (std::popcount(b.piece[i] & b.side[black]) - std::popcount(b.piece[i] & b.side[white]));
    if (net < -1) return false;
    // Capturing a queen and promoting to a queen gains at most 17.
    if (net < 16 && b.any([&](Move m, const Board &q) {
            int cost = b.at(m.to);
            if (!cost && m.to == b.ep && b.at(m.from) == pawn) cost = pawn;
            int after = net - price[cost] - (m.promote ? price[m.promote] - price[pawn] : 0);
            if (after >= -1) return false;
            return !q.any([&](Move n, const Board &) {
                return n.to == m.to && after + price[q.at(m.to)] +
                    (n.promote ? price[n.promote] - price[pawn] : 0) >= -1;
            });
        }))
        return false;
    return !rush(b, 1);
}
inline bool mate(const Board &q) {
    return q.check() && !q.any([](Move, const Board &) { return true; });
}
inline Table attacks(const Table &t, int n) {
    Table a;
    for (auto &[k, r] : t)
        if (r.plies() == 2 * n) {
            r.b.any([&](Move m, const Board &q) {
                save(a, r.next(m, q));
                return false;
            });
        }
    return a;
}
inline int eval(Move m, const Board &q) {
    std::string name = m.text();
    return (name == "f8b4" ? 0 : name == "g8f6" ? 1 : name == "d7d6" ? 2 : 3) + (!q.check() ? 5 : 0);
}
inline bool hit(const Table &t, const Row &q) {
    auto it = t.find(key(q.b));
    return it != t.end() && it->second.tick <= q.tick;
}
} // namespace
