// Independent finite mate search for the direct exits of a split opening.
// Each ply uses fresh move generation. No evaluations or hash cutoffs.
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
            destinations[king] = steps[enemy];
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
    return board.any([&](Move, const Board& after) {
        bool replied = false;
        bool escapes = after.any([&](Move, const Board& child) {
            replied = true;
            return n == 1 || !rush(child, n-1, checks_only);
        });
        return !escapes && (replied || after.check());
    }, checks_only || n == 1);
}

Board replay(std::istream& line);

// White moves first at an exit. Require mate against every move.
// At an internal row, output the individual attacks Black can punish.
void counters(const std::string& file, bool exits) {
    std::ifstream input(file);
    std::string row;
    int count = 0, hits = 0;
    while (std::getline(input, row)) {
        std::istringstream line(row);
        std::string side, stage;
        int clock;
        if (!(line >> side >> stage >> clock) || side != "White" ||
            (stage != "home" && stage != "exit" && stage != "guard"))
            throw std::runtime_error("Invalid row " + row);
        if (stage == "guard" || exits != (stage == "exit")) continue;
        Board b = replay(line);
        if (b.turn != white) throw std::runtime_error("Expected White to play");
        if (exits) {
            ++count;
            bool reply = false;
            bool escapes = b.any([&](Move, const Board& child) {
                reply = true;
                return !rush(child, 6, true);
            });
            if (!escapes && (reply || b.check())) {
                ++hits;
                std::cout << row << '\n';
            }
        } else {
            const std::string path = row.substr(row.rfind('\t') + 1);
            b.any([&](Move m, const Board& child) {
                ++count;
                if (rush(child, 6, true)) {
                    ++hits;
                    std::cout << path << " " << m.text() << '\n';
                }
                return false;
            });
        }
    }
    if (!count || !input.eof()) throw std::runtime_error("Missing or incomplete data");
    std::cerr << count << (exits ? " exits" : " attacks") << ", " << hits << " checking wins for Black\n";
}

// Credit the attacker for reaching the horizon even without a mate.
bool sustain(const Board& board, int n, int allowance) {
    if (n == 0) return true;
    return board.any([&](Move, const Board& after) {
        const int remaining = allowance - !after.check();
        if (remaining < 0) return false;
        bool replied = false;
        bool escapes = after.any([&](Move, const Board& child) {
            replied = true;
            return !sustain(child, n-1, remaining);
        });
        return !escapes && (replied || after.check());
    }, allowance == 0);
}

// Stop as soon as the attacker gives check, regardless of its consequences.
// In full mode, bypass the checking-move filter on every ply.
bool first_check(const Board& b, int n, bool full) {
    if (!full) {
        if (b.any([](Move, const Board&) { return true; }, true)) return true;
        if (n == 1) return false;
    }
    return b.any([&](Move, const Board& after) {
        if (after.check()) return true;
        if (n == 1) return false;
        bool replied = false;
        bool escapes = after.any([&](Move, const Board& child) {
            replied = true;
            return !first_check(child, n-1, full);
        });
        return replied && !escapes;
    });
}

void opening_checks(int n, bool full) {
    Board b = Board::initial();
    bool w = first_check(b, n, full);
    bool white_escapes = b.any([&](Move, const Board& after) {
        return !first_check(after, n, full);
    });
    std::cout << "First check by turn " << n << ": White " << (w ? "yes" : "no")
              << ", Black " << (white_escapes ? "no" : "yes") << '\n';
}

// When replaying a strategy, the opponent's moves are in UCI order.
// The stream stores only the player's own moves in preorder.
std::vector<std::pair<std::string, Board>> children(const Board& b) {
    std::vector<std::pair<std::string, Board>> result;
    b.any([&](Move m, const Board& next) {
        result.emplace_back(m.text(), next);
        return false;
    });
    std::sort(result.begin(), result.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    return result;
}

void check_plan(const Board& b, int n) {
    if (b.any([](Move m, const Board&) {
            std::cout << m.text() << '\n';
            return true;
        }, true)) return;
    if (n <= 1) throw std::runtime_error("No check at deadline");
    bool found = b.any([&](Move m, const Board& after) {
        auto replies = children(after);
        if (replies.empty()) return false;
        for (const auto& reply : replies)
            if (!first_check(reply.second, n-1, false)) return false;
        std::cout << m.text() << '\n';
        for (const auto& reply : replies) check_plan(reply.second, n-1);
        return true;
    });
    if (!found) throw std::runtime_error("Missing checking plan");
}

void avoid_plan(const Board& b, int n) {
    for (const auto& attack : children(b)) {
        const Board& after = attack.second;
        if (after.check()) throw std::runtime_error("Unexpected check");
        if (n == 1) continue;
        bool replied = false;
        bool found = after.any([&](Move m, const Board& child) {
            replied = true;
            if (first_check(child, n-1, false)) return false;
            std::cout << m.text() << '\n';
            avoid_plan(child, n-1);
            return true;
        });
        if (replied && !found) throw std::runtime_error("Missing defense");
    }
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

std::uint64_t perft(const Board& b, int depth) {
    if (depth == 0) return 1;
    std::uint64_t count = 0;
    b.any([&](Move, const Board& q) {
        count += perft(q, depth-1);
        return false;
    });
    return count;
}

// Compare both generators and export a move-by-move breakdown for Python.
void audit(const Board& board) {
    std::vector<std::string> moves, checks, fast;
    board.any([&](Move m, const Board& next) {
        if (next.check()) checks.push_back(m.text());
        moves.push_back(m.text() + (next.check() ? "+" : "") + "=" + std::to_string(perft(next, 1)));
        return false;
    });
    board.any([&](Move m, const Board&) {
        fast.push_back(m.text());
        return false;
    }, true);
    if (checks != fast) throw std::runtime_error("Inconsistent checking moves");
    std::sort(moves.begin(), moves.end());
    for (std::size_t i = 0; i < moves.size(); ++i) std::cout << (i ? " " : "") << moves[i];
    std::cout << '\n';
}

void controls() {
    if (perft(Board::initial(), 5) != 4865609) throw std::runtime_error("Opening perft failed");
    std::istringstream example("e2e4 d7d5 d1h5 d5e4 g1f3 e4f3 f1c4 f3g2");
    Board trap = replay(example);
    if (rush(trap, 1) || !rush(trap, 2)) throw std::runtime_error("Missed mate in two");
    if (sustain(Board::initial(), 1, 0) || !sustain(Board::initial(), 1, 1) ||
        !sustain(trap, 2, 0)) throw std::runtime_error("Incorrect check allowance");
    std::istringstream loss("f2f3 e7e5 g2g4 d8h4");
    Board mated = replay(loss);
    if (!mated.check() || perft(mated, 1) || rush(mated, 1) || sustain(mated, 1, 1))
        throw std::runtime_error("Wrong result after mate");
}
} // namespace

int main(int argc, char** argv) try {
    if (argc == 2 && std::string(argv[1]) == "--plans") {
        init();
        controls();
        avoid_plan(Board::initial(), 4);
        check_plan(Board::initial(), 5);
        return 0;
    }
    const bool pressure = argc == 5 && std::string(argv[3]) == "--sustain";
    if (argc != 3 && !pressure)
        throw std::runtime_error("Usage: rush DEPTH FILE.tsv [--sustain MAX_NONCHECKS] "
                                 "or rush --audit|--solve-exits|--counterattacks FILE.tsv "
                                 "or rush --first-check|--full-check DEPTH or rush --plans");
    init();
    controls();
    std::string option = argv[1];
    if (argc == 3 && (option == "--solve-exits" || option == "--counterattacks")) {
        counters(argv[2], option == "--solve-exits");
        return 0;
    }
    if (argc == 3 && (option == "--first-check" || option == "--full-check")) {
        const int n = std::stoi(argv[2]);
        if (n < 1 || std::to_string(n) != argv[2])
            throw std::runtime_error("Need a positive number of attacks");
        opening_checks(n, option == "--full-check");
        return 0;
    }
    bool compare = option == "--audit";
    int depth = compare ? 0 : std::stoi(option);
    if (!compare && (depth < 1 || std::to_string(depth) != option))
        throw std::runtime_error("Need a positive number of attacks");
    const int allowance = pressure ? std::stoi(argv[4]) : 0;
    if (pressure && (compare || allowance < 0 || allowance > depth || std::to_string(allowance) != argv[4]))
        throw std::runtime_error("Need an allowance between zero and the number of attacks");
    std::ifstream input(argv[2]);
    std::string row;
    int count = 0, hits = 0;
    while (std::getline(input, row)) {
        std::istringstream line(row);
        std::string side, stage;
        int clock;
        if (!(line >> side >> stage >> clock) || side != "White" ||
            (stage != "home" && stage != "exit" && stage != "guard"))
            throw std::runtime_error("Invalid row " + row);
        if (stage != "exit") continue;
        Board board = replay(line);
        if (board.turn != white) throw std::runtime_error("Expected White to play");
        ++count;
        if (compare) audit(board);
        else if (pressure ? sustain(board, depth, allowance) : rush(board, depth)) {
            std::cout << row << '\n';
            ++hits;
        }
    }
    if (!count || !input.eof()) throw std::runtime_error("Missing or incomplete data");
    std::cerr << count << " exits";
    if (pressure)
        std::cerr << ", " << hits << " forced mates or attacks sustained for " << depth
                  << " turns with a non-check allowance of " << allowance;
    else if (!compare) std::cerr << ", " << hits << " forced mates within " << depth << " attacks";
    std::cerr << '\n';
    return hits ? 1 : 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
