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
} // namespace

int main(int argc, char** argv) {
    if (argc != 3) throw std::runtime_error("Usage: quiet DEPTH OUTSTANDING.tsv");
    int depth = std::stoi(argv[1]);
    std::ifstream file(argv[2]);
    if (depth < 1 || !file) throw std::runtime_error("Invalid depth or input file");
    init();
    std::string row;
    int count = 0, wins = 0;
    while (std::getline(file, row)) {
        if (!row.empty() && row.back() == '\r') row.pop_back();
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
    std::cerr << "Searched " << count << " exit pairs, found " << wins << " candidates\n";
}
