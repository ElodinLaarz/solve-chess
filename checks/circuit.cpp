// Look for a checking defense with loops among the replies to a fixed
// opening. Export full paths. The Lean proof rechecks every escape and
// requires any unfinished leaf to repeat an ancestor on its own path.
#include "book.hpp"

namespace {
std::vector<Key> past;
bool repeated(const Board &b) {
    return std::find(past.begin(), past.end(), key(b)) != past.end();
}

// A positive result either closes a circuit or covers all legal escapes.
bool holds(const Board &b, int n) {
    if (repeated(b)) return true;
    if (n == 0) return mate(b);
    past.push_back(key(b));
    bool escaped = b.any([&](Move, const Board &s) {
        return !s.any([&](Move, const Board &t) { return holds(t, n - 1); }, true);
    });
    past.pop_back();
    // Each call follows a legal check, so no escape means mate.
    return !escaped;
}

void emit(const Board &b, int n, const std::string &path) {
    if (repeated(b)) {
        std::cout << "back " << path << "\n";
        return;
    }
    past.push_back(key(b));
    bool moved = false;
    b.any([&](Move a, const Board &s) {
        moved = true;
        for (int i = 1; i <= n; ++i) {
            if (s.any([&](Move d, const Board &t) {
                    if (!holds(t, i - 1)) return false;
                    emit(t, i - 1, path + " " + a.text() + " " + d.text());
                    return true;
                }, true)) return false;
        }
        throw std::runtime_error("Missing checking reply after " + path);
    });
    if (!moved) std::cout << "mate " << path << "\n";
    past.pop_back();
}

// A loop does not by itself rule out a dead position. Supply a separate
// cooperative route to checkmate, allowing all moves by both players.
bool witness(const Board &b, int n, std::string &path) {
    if (mate(b)) return true;
    if (n == 0) return false;
    return b.any([&](Move m, const Board &s) {
        if (!witness(s, n - 1, path)) return false;
        path = " " + m.text() + path;
        return true;
    }, n == 1);
}

void search(const Table &rows, int turn) {
    int found = 0;
    auto requests = attacks(rows, turn);
    for (auto &[k, r] : requests) {
        // Separate cycles from the earlier checking mate search.
        if (rush(r.b, 6, true)) continue;
        r.b.any([&](Move m, const Board &t) {
            if (!holds(t, 5)) return false;
            int depth = 0;
            while (depth < 5 && !holds(t, depth)) ++depth;
            std::string live;
            for (int n = 1; n <= 6; ++n) {
                if (witness(t, n, live)) break;
                if (n == 6) throw std::runtime_error("No witness at " + r.path);
            }
            auto path = r.path + " " + m.text();
            std::cout << "start " << depth << " " << path << "\n";
            std::cout << "live" << live << "\n";
            emit(t, depth, path);
            ++found;
            return false;
        }, true);
    }
    std::cerr << "Turn " << turn + 1 << ", " << requests.size() << " attacks, "
              << found << " defenses\n";
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 2) throw std::runtime_error("Usage: circuit BOOK.tsv");
    init();
    load(argv[1]);
    home.insert(orig.begin(), orig.end());
    for (int i = 1; i <= 3; ++i) search(home, i);
    search(old, 4);
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
