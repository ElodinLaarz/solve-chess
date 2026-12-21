// Look for fifth attacks that let the defender force mate.
// Emit a checking move followed by a complete subtree for each escape.
// A failed search leaves the move open.
#include "board.hpp"

namespace {
void plan(const Board& b, int n, const std::string& path) {
    for (int depth = 1; depth <= n; ++depth) {
        if (b.any([&](Move m, const Board& q) {
            bool escaped = q.any([&](Move, const Board& r) {
                return depth == 1 || !rush(r, depth - 1, true);
            });
            if (escaped) return false;
            auto next = path + " " + m.text();
            std::cout << next << '\n';
            q.any([&](Move a, const Board& r) {
                plan(r, depth - 1, next + " " + a.text());
                return false;
            });
            return true;
        }, true)) return;
    }
    throw std::runtime_error("Missing reply after " + path);
}
}

int main(int argc, char** argv) try {
    if (argc != 2) throw std::runtime_error("Usage: escape EXITS.tsv");
    init();
    std::ifstream in(argv[1]);
    std::string text;
    int count = 0, legal = 0, hits = 0;
    while (std::getline(in, text)) {
        if (!text.empty() && text.back() == '\r') text.pop_back();
        std::istringstream line(text);
        std::string side, kind;
        int clock;
        if (!(line >> side >> kind >> clock) || side != "White" || kind != "exit" ||
            std::count(text.begin(), text.end(), '\t') != 3)
            throw std::runtime_error("Invalid exit row");
        Board b = replay(line);
        if (b.turn != white) throw std::runtime_error("Expected White to play");
        ++count;
        auto path = text.substr(text.rfind('\t') + 1);
        b.any([&](Move a, const Board& r) {
            ++legal;
            if (rush(r, 6, true)) {
                ++hits;
                plan(r, 6, path + " " + a.text());
            }
            return false;
        });
    }
    if (!count || !in.eof() || !std::cout) throw std::runtime_error("Incomplete exit scan");
    std::cerr << count << " exits, " << legal << " fifth attacks, " << hits << " refutations\n";
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
