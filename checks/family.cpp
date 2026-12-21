// Find a small set of outstanding fifth attacks across several books.
// This proposes rows only. Family.lean verifies the whole graph again.
#include "book.hpp"
#include <random>

namespace {
struct Position {
    Row row;
    unsigned books = 0;
    bool active = true;
    std::vector<int> supports = {};
    bool root = false;
    // Keep a separate paired witness even when a shorter home path
    // supplies the lowest clock for the same key.
    Row exitRow = {};
    bool fourth() const { return books != 0; }
};

// One requirement per (Black-to-move key, actual clock). Each active
// predecessor needs at least one answer at this clock.
struct Requirement {
    int clock;
    int ways = 0;
    std::vector<std::pair<int, Move>> users = {};
};

// One external request at the earliest clock can supply several
// requirements. Keep a legal fourth-reply history as a witness.
struct Request {
    Board board;
    std::vector<int> times = {};
    int earliest = 150;
    int parent = -1;
    Move move = {};
    unsigned books = 0;
    bool open = false;
};

std::vector<Position> rows;
std::vector<Requirement> needs;
std::vector<Request> requests;
std::unordered_map<Key, int, Hash> indexWhite, indexBlack;
std::map<Key, int> safe;
std::set<Key> checking;

void book(const std::string &path, unsigned source) {
    std::ifstream file(path);
    std::string line, side, stage;
    while (std::getline(file, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream in(line);
        int n;
        if (!(in >> side >> stage >> n) || side != "White" || n < 0 || n >= 150 ||
            std::count(line.begin(), line.end(), '\t') != 3)
            throw std::runtime_error("Bad opening row " + line);
        Row r{replay(in), n, line.substr(line.rfind('\t') + 1)};
        if (stage == "guard") {
            save(guard, r);
            continue;
        }
        if (r.b.turn != white || (stage != "exit" && stage != "home") ||
            (stage == "exit" ? r.plies() != 8 : r.plies() > 6))
            throw std::runtime_error("Bad opening stage " + line);
        auto [it, fresh] = indexWhite.emplace(key(r.b), int(rows.size()));
        if (fresh) rows.push_back({r});
        auto &x = rows[it->second];
        if (r.tick < x.row.tick) x.row = r;
        x.root |= r.plies() == 2;
        if (stage == "exit") {
            if (!x.fourth() || r.tick < x.exitRow.tick) x.exitRow = r;
            x.books |= source;
        }
    }
    if (!file.eof() || rows.empty()) throw std::runtime_error("Missing book " + path);
}

void independent(const std::string &path, bool plans) {
    std::ifstream file(path);
    std::string line;
    while (std::getline(file, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (plans) line = line.substr(0, line.find('\t'));
        std::istringstream in(line);
        Board b = replay(in);
        if (line.empty() || (b.turn == black) != plans) throw std::runtime_error("Bad guard " + line);
        if (plans) checking.insert(key(b));
        else save(guard, {b, 0, line});
    }
    if (!file.eof()) throw std::runtime_error("Missing defenses " + path);
}

void solvedCircuits(const std::string &path) {
    std::ifstream file(path);
    std::string line, side, kind;
    int n;
    while (std::getline(file, line)) {
        std::istringstream in(line);
        if (!(in >> side >> kind >> n) || side != "White" || kind != "exit" || n < 0 || n >= 150)
            throw std::runtime_error("Invalid circuit entry");
        auto b = replay(in);
        if (b.turn != white) throw std::runtime_error("Wrong circuit turn");
        auto [it, fresh] = safe.emplace(key(b), n);
        if (!fresh) it->second = std::min(it->second, n);
    }
    if (!file.eof()) throw std::runtime_error("Missing circuits " + path);
}

void collect() {
    for (auto &[k, r] : guard) safe[k] = 0;
    for (int i = 0; i < int(rows.size()); ++i) {
        auto &x = rows[i];
        auto &r = x.row;
        if (auto it = safe.find(key(r.b)); it != safe.end() && it->second <= r.tick) {
            x.active = false;
            continue;
        }
        if (x.fourth() && !balanced(r.b)) throw std::runtime_error("Imbalance at " + r.path);
        r.b.any([&](Move m, const Board &p) {
            int n = tick(r.b, m, r.tick);
            auto [it, fresh] = indexBlack.emplace(key(p), int(requests.size()));
            if (fresh) requests.push_back({p});
            auto &f = requests[it->second];
            if (x.fourth()) {
                int witnessed = tick(x.exitRow.b, m, x.exitRow.tick);
                if (witnessed < f.earliest) {
                    f.earliest = witnessed;
                    f.parent = i;
                    f.move = m;
                }
                f.books |= x.books;
            }
            int j = -1;
            for (int a : f.times) if (needs[a].clock == n) j = a;
            if (j < 0) {
                j = int(needs.size());
                f.times.push_back(j);
                needs.push_back({n});
            }
            needs[j].users.emplace_back(i, m);
            return false;
        });
    }
    for (auto &f : requests) {
        f.open = f.parent >= 0;
        bool covered = checking.contains(key(f.board)) || f.board.any([&](Move m, const Board &q) {
            auto k = key(q);
            if (mate(q)) return true;
            if (auto it = safe.find(k); it != safe.end()) {
                if (!it->second) return true;
                for (int j : f.times)
                    if (it->second <= tick(f.board, m, needs[j].clock)) ++needs[j].ways;
            }
            auto it = indexWhite.find(k);
            if (it == indexWhite.end()) return false;
            auto &x = rows[it->second];
            for (int j : f.times) {
                if (x.row.tick > tick(f.board, m, needs[j].clock)) continue;
                ++needs[j].ways;
                x.supports.push_back(j);
            }
            return false;
        });
        for (int j : f.times) {
            auto &a = needs[j];
            a.ways += covered + int(f.earliest <= a.clock);
            if (!a.ways) throw std::runtime_error("No reply after " + rows[a.users.front().first].row.path);
        }
    }
}

// Propagate a lost answer backwards. Mark a row before visiting its
// predecessors so cycles terminate. A failed deletion rolls back every
// decrement, including those made before the first lost root.
std::vector<int> lost;
bool removeUsers(int j) {
    if (needs[j].ways) return true;
    for (auto [i, m] : needs[j].users) {
        auto &x = rows[i];
        if (!x.active) continue;
        if (x.root) return false;
        x.active = false;
        lost.push_back(i);
        for (int a : x.supports) --needs[a].ways;
        for (int a : x.supports) if (!removeUsers(a)) return false;
    }
    return true;
}

bool drop(Request &f) {
    lost.clear();
    for (int j : f.times) if (f.earliest <= needs[j].clock) --needs[j].ways;
    for (int j : f.times) {
        if (removeUsers(j)) continue;
        for (int i : lost) {
            rows[i].active = true;
            for (int a : rows[i].supports) ++needs[a].ways;
        }
        for (int a : f.times) if (f.earliest <= needs[a].clock) ++needs[a].ways;
        return false;
    }
    f.open = false;
    return true;
}

void write(const std::string &stem) {
    std::ofstream graph(stem + "-graph.tsv"), out(stem + "-open.tsv"), guards(stem + "-guard.txt");
    for (auto &x : rows)
        if (x.active) graph << (x.row.plies() == 8 ? "exit" : "home") << "\t" << x.row.tick << "\t" << x.row.path << "\n";
    for (auto &[k, r] : guard) guards << r.path << "\n";
    int other = 0, later = 0;
    for (auto &f : requests) {
        if (!f.open) continue;
        // Ask only for the earliest clock still relying on this request.
        // An earlier local attack can transpose here without an active
        // fourth-reply witness. In that case use the original stronger pair.
        int bound = 150, parent = -1;
        Move move{};
        for (int j : f.times) {
            auto &a = needs[j];
            if (a.clock < f.earliest || a.ways != 1) continue;
            for (auto [i, m] : a.users)
                if (rows[i].active) bound = std::min(bound, a.clock);
        }
        if (bound == 150) throw std::runtime_error("Unused request");
        for (int j : f.times)
            if (needs[j].clock == bound)
                for (auto [i, m] : needs[j].users)
                    if (rows[i].active && rows[i].fourth() &&
                        tick(rows[i].exitRow.b, m, rows[i].exitRow.tick) == bound) {
                        parent = i;
                        move = m;
                    }
        if (parent < 0) {
            ++other;
            parent = f.parent;
            move = f.move;
            bound = f.earliest;
        } else if (bound > f.earliest) ++later;
        out << bound << "\t" << rows[parent].exitRow.path << " " << move.text() << "\n";
    }
    graph.close();
    out.close();
    guards.close();
    if (!graph || !out || !guards) throw std::runtime_error("Cannot write replay files");
    std::cerr << later << " relaxed clocks, " << other << " original witnesses\n";
}

// Try one deterministic deletion order per book, preferring its requests
// last. Monotonicity makes each result inclusion-minimal for these choices.
// Different orders can yield different sizes.
void run(const std::string &stem, int books) {
    std::vector<int> initial, enabled, order;
    for (auto &a : needs) initial.push_back(a.ways);
    for (int i = 0; i < int(rows.size()); ++i) if (rows[i].active) enabled.push_back(i);
    for (int i = 0; i < int(requests.size()); ++i) if (requests[i].open) order.push_back(i);
    int best = int(order.size()) + 1;
    for (int pass = 0; pass < books; ++pass) {
        for (int i : enabled) rows[i].active = true;
        for (size_t i = 0; i < needs.size(); ++i) needs[i].ways = initial[i];
        std::mt19937 rng(pass);
        std::vector<std::pair<bool, unsigned>> scores(requests.size());
        for (int i : order) {
            requests[i].open = true;
            scores[i] = {bool(requests[i].books & (1u << pass)), rng()};
        }
        std::sort(order.begin(), order.end(), [&](int a, int b) {
            return scores[a] != scores[b] ? scores[a] < scores[b] : a < b;
        });
        int left = 0;
        for (int i : order) if (!drop(requests[i])) ++left;
        std::cerr << "Order " << pass << " retains " << left << " of " << order.size() << " requests\n";
        if (left < best) {
            best = left;
            write(stem);
        }
    }
}
} // namespace

int main(int argc, char **argv) try {
    if (argc < 6 || argc > 37)
        throw std::runtime_error("Usage: family STEM CHECK_RUNS.tsv CIRCUITS.tsv GUARDS.txt BOOK.tsv...");
    init();
    for (int j = 5; j < argc; ++j) book(argv[j], 1u << (j - 5));
    independent(argv[4], false);
    independent(argv[2], true);
    solvedCircuits(argv[3]);
    collect();
    run(argv[1], argc - 5);
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
