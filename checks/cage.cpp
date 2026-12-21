// Produce candidate histories with all 32 pieces. The two replays check
// membership in the family, legality, the clocks and liveness separately.
#include "book.hpp"
#include <unordered_set>

namespace {
struct Path {
    Board b;
    std::string moves;
};

Mask fixedSquares() {
    Mask mask = 0;
    for (auto s : {"e1", "d1", "c2", "d2", "e2", "f2", "d3", "e3", "g3",
                   "d4", "h4", "c5", "d7", "f7", "e8"})
        mask |= bit(8 * (s[1]-'1') + (s[0]-'a'));
    return mask;
}

bool allowed(Move m, const Board &b) {
    static const Mask fixed = fixedSquares();
    return !(fixed & (bit(m.from) | bit(m.to))) && b.at(m.to) == empty &&
           !(b.at(m.from) == pawn && m.to == b.ep);
}

// Try Qg3, d3, Qf2#. This is a cooperative continuation, independent
// of the checking strategy. The mover on the first turn is Black.
bool alive(Board q) {
    for (Move m : {Move{31,22}, Move{11,19}, Move{22,13}}) {
        if (!q.any([&](Move a, const Board &) {
            return m.from == a.from && m.to == a.to && m.promote == a.promote;
        })) return false;
        q.apply(m);
    }
    return mate(q);
}

// Keep one representative per position key in this layer. This search
// supplies examples, so a discarded history carries no proof obligation.
std::vector<Path> advance(const std::vector<Path> &positions) {
    std::vector<Path> next;
    std::unordered_set<Key, Hash> seen;
    for (const auto &r : positions) {
        r.b.any([&](Move m, const Board &q) {
            if (allowed(m,r.b) && seen.insert(key(q)).second)
                next.push_back({q, r.moves + " " + m.text()});
            return false;
        });
    }
    return next;
}
}

int main(int argc, char **argv) try {
    if (argc != 2 || (std::string(argv[1]) != "3" && std::string(argv[1]) != "7"))
        throw std::runtime_error("Usage: cage 3|7");
    init();
    const std::string prefix = "e2e4 e7e5 f2f3 f8c5 e1e2 d8h4";
    std::istringstream in(prefix);
    std::vector<Path> positions = {{replay(in),prefix}};
    const int depth = std::stoi(argv[1]);
    for (int i = 0; i < depth; ++i) positions = advance(positions);
    size_t count = 0;
    for (const auto &r : positions) {
        if (!alive(r.b)) continue;
        std::cout << r.moves << '\n';
        ++count;
    }
    if (!std::cout || !count) throw std::runtime_error("Empty or incomplete output");
    std::cerr << positions.size() << " keys, " << count << " paths to mate\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
