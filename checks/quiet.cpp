// Look for a forced mate with at most one non-checking reply on each path.
// Only the emitted certificates are trusted after independent kernel replay.
#include "board.hpp"

namespace {
bool win(const Board& b, int depth, bool quiet);

// A reply must give mate or leave at least one escape, all of which lose.
bool finishes(const Board& next, int depth, bool quiet) {
    bool moved = false;
    bool escaped = next.any([&](Move, const Board& child) {
        moved = true;
        return depth == 1 || !win(child, depth - 1, quiet);
    });
    return !escaped && (moved || next.check());
}

bool win(const Board& b, int depth, bool quiet) {
    if (!quiet) return rush(b, depth, true);
    return b.any([&](Move, const Board& next) {
        return finishes(next, depth, next.check());
    }, depth == 1);
}

// Replay successful searches at increasing depths, preferring checks
// when they have the same deadline. Emit a complete path for each edge.
void emit(const Board& b, int depth, bool quiet, const std::string& path) {
    b.any([&](Move a, const Board& after) {
        for (int k = 1; k <= depth; ++k) {
            for (int allowance = 0; allowance <= int(quiet); ++allowance) {
                if (after.any([&](Move d, const Board& next) {
                    bool left = allowance && next.check();
                    if (!finishes(next, k, left)) return false;
                    std::string more = path + " " + a.text() + " " + d.text();
                    std::cout << more << '\n';
                    emit(next, k - 1, left, more);
                    return true;
                }, allowance == 0 || k == 1)) return false;
            }
        }
        throw std::runtime_error("Missing winning reply after " + path + " " + a.text());
    });
}
// The first move belongs to the defender when replaying a request
// after the fifth attack. Include that move in the allowance.
bool answer(const Board& b, int depth, const std::string& path) {
    if (!win(b, depth, true)) return false;
    for (int n = 1; n <= depth; ++n) {
        if (b.any([&](Move d, const Board& q) {
            if (!finishes(q, n, q.check())) return false;
            auto line = path + " " + d.text();
            std::cout << line << '\n';
            emit(q, n - 1, q.check(), line);
            return true;
        })) return true;
    }
    throw std::runtime_error("Missing first move after " + path);
}
} // namespace

int main(int argc, char** argv) try {
    bool requests = argc == 4 && std::string(argv[3]) == "--requests";
    bool fifth = requests || (argc == 4 && std::string(argv[3]) == "--escapes");
    if (argc != 3 && !fifth) throw std::runtime_error("Usage: quiet DEPTH FILE [--escapes|--requests]");
    int depth = std::stoi(argv[1]);
    std::ifstream file(argv[2]);
    if (depth < 1 || std::to_string(depth) != argv[1] || !file) throw std::runtime_error("Invalid depth or input file");
    init();
    std::string row;
    int count = 0, wins = 0;
    while (std::getline(file, row)) {
        if (!row.empty() && row.back() == '\r') row.pop_back();
        if (fifth) {
            if (std::count(row.begin(), row.end(), '\t') != (requests ? 1 : 3))
                throw std::runtime_error("Bad request or escape row");
            auto first = row.find('\t') + 1;
            auto path = row.substr(first, row.find('\t', first) - first);
            std::istringstream line(path);
            auto b = replay(line);
            if (b.turn != black || std::count(path.begin(), path.end(), ' ') != 8)
                throw std::runtime_error("Expected a fifth attack");
            ++count;
            if (answer(b, depth, path)) ++wins;
            continue;
        }
        std::istringstream in(row);
        std::string side, kind;
        int clock;
        if (!(in >> side >> kind >> clock) || side != "White" || kind != "exit")
            throw std::runtime_error("Expected a White exit");
        Board b = replay(in);
        ++count;
        bool moved = false;
        bool escaped = b.any([&](Move, const Board& child) {
            moved = true;
            return !win(child, depth, true);
        });
        if (moved && !escaped) {
            ++wins;
            emit(b, depth, true, row.substr(row.rfind('\t') + 1));
        }
    }
    if (!count || file.bad()) throw std::runtime_error("Missing exit rows");
    std::cerr << "Searched " << count << (fifth ? " attacks" : " exit pairs")
              << ", found " << wins << " candidates\n";
    if (!std::cout.flush()) throw std::runtime_error("Cannot write output");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
