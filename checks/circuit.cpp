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
bool holds(const Board &b, int n, bool quiet = false) {
    if (repeated(b)) return true;
    if (n == 0) return !b.any([](Move, const Board &) { return true; });
    past.push_back(key(b));
    bool escaped = b.any([&](Move, const Board &s) {
        return !s.any([&](Move, const Board &t) {
            return holds(t, n - 1, quiet && t.check());
        }, !quiet);
    });
    past.pop_back();
    // A stalemate also suffices when a non-check is allowed.
    return !escaped;
}

// On the fifth move allow one non-check on each branch. Export every
// position after a defense, including the entry and any mates. The
// all-clock checker reconstructs the edges independently.
void collect(const Board &p, int n, bool quiet, const std::string &path) {
    for (int i = 1; i <= n; ++i) {
        for (int allow = 0; allow <= int(quiet); ++allow) {
            if (p.any([&](Move d, const Board &q) {
                bool left = allow && q.check();
                if (!holds(q, i - 1, left)) return false;
                if (repeated(q)) return true;
                auto next = path + " " + d.text();
                std::cout << next << "\n";
                past.push_back(key(q));
                q.any([&](Move a, const Board &r) {
                    collect(r, i - 1, left, next + " " + a.text());
                    return false;
                });
                past.pop_back();
                return true;
            }, !allow)) return;
        }
    }
    throw std::runtime_error("No defense after " + path);
}

void fifth(const std::string &file, bool probe) {
    std::ifstream in(file);
    std::string path;
    while (std::getline(in, path)) {
        if (!path.empty() && path.back() == '\r') path.pop_back();
        if (probe) {
            if (std::count(path.begin(), path.end(), '\t') != 1)
                throw std::runtime_error("Expected a timed request");
            path.erase(0, path.find('\t') + 1);
        }
        if (std::count(path.begin(), path.end(), ' ') != 8)
            throw std::runtime_error("Expected nine moves");
        std::istringstream line(path);
        Board p = replay(line);
        if (!probe) collect(p, 7, true, path);
        else if (p.any([](Move, const Board &q) { return holds(q, 5, q.check()); }))
            collect(p, 6, true, path);
    }
    if (!in.eof()) throw std::runtime_error("Missing defense seeds");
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
    init();
    bool probe = argc == 3 && std::string(argv[1]) == "--probe";
    if (argc == 3 && (probe || std::string(argv[1]) == "--hold")) {
        fifth(argv[2], probe);
        return 0;
    }
    if (argc != 2) throw std::runtime_error("Usage: circuit BOOK.tsv | --hold SEEDS | --probe REQUESTS");
    load(argv[1]);
    home.insert(orig.begin(), orig.end());
    for (int i = 1; i <= 3; ++i) search(home, i);
    search(old, 4);
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
