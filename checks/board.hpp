// Shared legal move generator for the opening search and the mate checks.
// Both programs are single translation units. Keep tables local to each.
#pragma once

#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
enum Kind { empty, pawn, knight, bishop, rook, queen, king };
constexpr int white = 0, black = 1;
constexpr int delta[] = {1, 8, -1, -8, 7, 9, -7, -9};
Mask jumps[64], steps[64], takes[2][64], rays[64][8], aligned[64], between[64][64];

Mask bit(int s) { return Mask(1) << s; }
int file(int s) { return s % 8; }
int rank(int s) { return s / 8; }
int pop(Mask& x) {
    int s = std::countr_zero(x);
    x &= x - 1;
    return s;
}

int distance(int s, int t) {
    return std::max(std::abs(rank(t) - rank(s)), std::abs(file(t) - file(s)));
}

void init() {
    for (int s = 0; s < 64; ++s) {
        for (int t = 0; t < 64; ++t) {
            int df = std::abs(file(t) - file(s)), dr = rank(t) - rank(s);
            if (df * std::abs(dr) == 2) jumps[s] |= bit(t);
            if (distance(s, t) == 1) steps[s] |= bit(t);
            if (std::abs(dr) == 1 && df == 1) takes[dr < 0][s] |= bit(t);
        }
        for (int d = 0; d < 8; ++d) {
            int step = delta[d];
            for (int t = s + step; t >= 0 && t < 64 && distance(t, t-step) == 1; t += step) {
                between[s][t] = rays[s][d];
                rays[s][d] |= bit(t);
            }
            aligned[s] |= rays[s][d];
        }
    }
}

Mask slide(int s, Mask occupied, int start, int end) {
    Mask result = 0;
    for (int d = start; d < end; ++d) {
        Mask ray = rays[s][d], blockers = ray & occupied;
        if (blockers) {
            int first = delta[d] > 0 ? std::countr_zero(blockers) : 63 - std::countl_zero(blockers);
            ray ^= rays[first][d];
        }
        result |= ray;
    }
    return result;
}

struct Move {
    int from, to, promote = empty;
    std::string text() const {
        std::string s = "a1a1";
        s[0] += file(from);
        s[1] += rank(from);
        s[2] += file(to);
        s[3] += rank(to);
        if (promote) s += " pnbrqk"[promote];
        return s;
    }
};

struct Board {
    Mask side[2]{}, piece[7]{};
    int turn = white, ep = -1, rights = 15;

    static Board initial() {
        Board b;
        constexpr Kind back[] = {rook, knight, bishop, queen, king, bishop, knight, rook};
        for (int s = 0; s < 16; ++s) {
            b.side[white] |= bit(s);
            b.side[black] |= bit(s ^ 56);
            b.piece[s < 8 ? back[s] : pawn] |= bit(s) | bit(s ^ 56);
        }
        return b;
    }

    Mask of(int c, Kind kind) const { return side[c] & piece[kind]; }
    int king_at(int c) const { return std::countr_zero(of(c, king)); }

    int at(int square) const {
        for (int k = pawn; k <= king; ++k)
            if (piece[k] & bit(square)) return k;
        return empty;
    }

    bool attacked(int s, int by) const {
        if ((takes[1-by][s] & of(by, pawn)) | (jumps[s] & of(by, knight)) |
            (steps[s] & of(by, king))) return true;
        Mask pieces = (piece[bishop] | piece[rook] | piece[queen]) & side[by] & aligned[s];
        if (!pieces) return false;
        Mask all = side[0] | side[1];
        return (slide(s, all, 0, 4) & pieces & (piece[rook] | piece[queen])) ||
               (slide(s, all, 4, 8) & pieces & (piece[bishop] | piece[queen]));
    }

    bool check() const { return attacked(king_at(turn), 1-turn); }

    void apply(Move m) {
        int s = m.from, t = m.to, kind = at(s), victim = at(t);
        if (victim) {
            side[1-turn] ^= bit(t);
            piece[victim] ^= bit(t);
        }
        if (kind == pawn && t == ep) {
            Mask gone = bit(t + (turn == white ? -8 : 8));
            side[1-turn] ^= gone;
            piece[pawn] ^= gone;
        }
        side[turn] ^= bit(s) | bit(t);
        piece[kind] ^= bit(s);
        piece[m.promote ? m.promote : kind] |= bit(t);
        ep = kind == pawn && std::abs(s-t) == 16 ? (s+t)/2 : -1;
        if (kind == king) {
            rights &= ~(3 << (2*turn));
            if (std::abs(s-t) == 2) {
                Mask shift = bit(s + (t > s ? 3 : -4)) | bit((s+t)/2);
                piece[rook] ^= shift;
                side[turn] ^= shift;
            }
        }
        for (int i = 0; i < 4; ++i) {
            int corner = (i / 2) * 56 + (i % 2) * 7;
            if (s == corner || t == corner) rights &= ~(1 << i);
        }
        turn = 1-turn;
    }

    // Visit legal moves until the visitor succeeds. On the final attacking
    // turn, only a check can win. Keep potential discovered checks as well
    // as all promotions, en passant candidates and castles.
    template<class Visitor>
    bool any(Visitor visit, bool checks = false) const {
        int me = king_at(turn), enemy = king_at(1-turn);
        auto try_move = [&](Move m) {
            Board next = *this;
            next.apply(m);
            if (next.attacked(next.king_at(turn), 1-turn)) return false;
            return (!checks || next.check()) && visit(m, next);
        };
        Mask all = side[0] | side[1], discover = 0;
        Mask destinations[7]{};
        if (checks) {
            destinations[pawn] = takes[1-turn][enemy];
            destinations[knight] = jumps[enemy];
            destinations[bishop] = slide(enemy, all, 4, 8);
            destinations[rook] = slide(enemy, all, 0, 4);
            destinations[queen] = destinations[rook] | destinations[bishop];
            // A legal king move cannot give direct check. Discovered
            // checks and castling bypass the destination filter.
            Mask candidates = (piece[queen] | piece[bishop] | piece[rook]) & side[turn] & aligned[enemy];
            while (candidates) {
                Mask block = between[enemy][pop(candidates)] & all;
                if (std::has_single_bit(block)) discover |= block;
            }
        }
        for (Kind kind : {queen, knight, bishop, rook, pawn, king}) {
            Mask sources = of(turn, kind);
            while (sources) {
                int s = pop(sources);
                Mask targets = 0;
                if (kind == pawn) {
                    int step = turn == white ? 8 : -8;
                    if (!(all & bit(s+step))) {
                        targets = bit(s+step);
                        if (rank(s) == (turn == white ? 1 : 6) && !(all & bit(s+2*step)))
                            targets |= bit(s+2*step);
                    }
                    targets |= takes[turn][s] & (side[1-turn] | (ep >= 0 ? bit(ep) : 0));
                } else if (kind == knight) targets = jumps[s];
                else if (kind == king) targets = steps[s];
                else targets = slide(s, all, kind == bishop ? 4 : 0, kind == rook ? 4 : 8);
                targets &= ~side[turn];
                bool special = kind == pawn && (rank(s) == (turn == white ? 6 : 1) || ep >= 0);
                if (checks && !special && !(discover & bit(s))) targets &= destinations[kind];
                for (Mask set : {targets & side[1-turn], targets & ~side[1-turn]}) {
                    while (set) {
                        int t = pop(set);
                        if (kind == pawn && (rank(t) == 0 || rank(t) == 7)) {
                            for (int choice = queen; choice >= knight; --choice)
                                if (try_move({s, t, choice})) return true;
                        } else if (try_move({s, t})) return true;
                    }
                }
            }
        }
        int can = (rights >> (2*turn)) & 3;
        if (can && !check()) {
            if ((can & 1) && !(all & (bit(me-1) | bit(me-2) | bit(me-3))) &&
                !attacked(me-1, 1-turn) && try_move({me, me-2})) return true;
            if ((can & 2) && !(all & (bit(me+1) | bit(me+2))) &&
                !attacked(me+1, 1-turn) && try_move({me, me+2})) return true;
        }
        return false;
    }
};

// Same recurrence as Develop.rush. At depth one only mate
// succeeds, so avoid generating quiet attacks at that depth.
bool rush(const Board& board, int n, bool checks_only = false) {
    if (n <= 0) return false;
    return board.any([&](Move, const Board& after) {
        bool replied = false;
        bool escapes = after.any([&](Move, const Board& child) {
            replied = true;
            return n == 1 || !rush(child, n-1, checks_only);
        });
        return !escapes && (replied || after.check());
    }, checks_only || n == 1);
}

Board replay(std::istream& line) {
    Board board = Board::initial();
    std::string token;
    while (line >> token) {
        Board child;
        if (!board.any([&](Move m, const Board& next) {
                if (m.text() != token) return false;
                child = next;
                return true;
            })) throw std::runtime_error("Illegal move " + token);
        board = child;
    }
    return board;
}

} // namespace
