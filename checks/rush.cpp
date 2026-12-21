// Independent finite mate search for the direct exits of a split opening.
// Each ply uses fresh move generation. No evaluations or hash cutoffs.
#include "board.hpp"

namespace {

// White moves first at an exit. Require mate against every move.
// At an internal row, output the individual attacks Black can punish.
void counters(const std::string& file, bool exits) {
    std::ifstream input(file);
    std::string row;
    int count = 0, hits = 0;
    while (std::getline(input, row)) {
        if (!row.empty() && row.back() == '\r') row.pop_back();
        if (std::count(row.begin(), row.end(), '\t') != 3)
            throw std::runtime_error("Expected four tab-separated columns");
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
        if (!row.empty() && row.back() == '\r') row.pop_back();
        if (std::count(row.begin(), row.end(), '\t') != 3)
            throw std::runtime_error("Expected four tab-separated columns");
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
