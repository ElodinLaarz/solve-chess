// Common leaf search and liveness witnesses for opening certificates.
#pragma once

#include "book.hpp"

namespace {
using Path = std::vector<Move>;

std::string text(const Path &path) {
    std::string out;
    for (Move m : path) out += " " + m.text();
    return out;
}

bool witness(const Board &b, int depth, Path &line) {
    if (!depth) return mate(b);
    return b.any([&](Move m, const Board &q) {
        line.push_back(m);
        if (witness(q, depth-1, line)) return true;
        line.pop_back();
        return false;
    }, depth == 1);
}

inline std::string proof(size_t i, const Board &b, const std::vector<Path> &lines) {
    Path live;
    std::string out;
    for (const Path &path : lines) {
        out += "line" + text(path) + "\n";
        if (live.empty() || path.size() < live.size()) {
            Board q = b;
            for (Move m : path) q.apply(m);
            if (mate(q)) live = path;
        }
    }
    for (int n = 1; n <= 5 && (live.empty() || int(live.size()) > n); ++n) {
        Path trial;
        if (witness(b,n,trial)) live = trial;
    }
    if (live.empty()) throw std::runtime_error("Missing liveness witness " + std::to_string(i));
    return "hold " + std::to_string(i) + text(live) + "\n" + out;
}

// Shorten every continuation independently. Playing the first move of
// a longer proof at every visit could let the opponent claim a draw.
inline void force(const Board &b, int depth, Path &path, std::vector<Path> &lines) {
    for (int n = 1; n <= depth; ++n) {
        Move chosen{};
        int best = -1;
        b.any([&](Move d, const Board &q) {
            int count = 0;
            bool escaped = q.any([&](Move, const Board &p) {
                ++count;
                return (best >= 0 && count >= best) || n == 1 || !rush(p,n-1,true);
            });
            if (!escaped && (count || q.check())) {
                best = count;
                chosen = d;
            }
            return best == 0;
        },true);
        if (best < 0) continue;
        Board q = b;
        q.apply(chosen);
        path.push_back(chosen);
        if (!best) lines.push_back(path);
        q.any([&](Move a, const Board &r) {
            path.push_back(a);
            force(r,n-1,path,lines);
            path.pop_back();
            return false;
        });
        path.pop_back();
        return;
    }
    throw std::runtime_error("Missing mating line");
}
} // namespace
