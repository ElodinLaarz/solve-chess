// Write one finite tree answering every check for each request outside
// the proposed circuits. Lean replays every branch without trusting the
// search, its cache, the choice of horizon or the list of exceptions.
#include "book.hpp"

#include <unordered_map>

namespace {
struct Hash {
    size_t operator()(const Key &k) const {
        Mask h = 31;
        for (auto x : k) h = std::rotl(h ^ x, 13) * 0xff51afd7ed558ccdULL;
        return h;
    }
};
struct Interval {
    int yes = 0;
    int no = 1000;
};
std::unordered_map<Key, Interval, Hash> limits;

// Mate sustains a run of any length. After a check, every escape
// must admit another run of length n - 1.
bool sustain(const Board &b, int n) {
    if (n == 0) return true;
    if (n == 1) return b.any([](Move, const Board &) { return true; }, true);
    auto &d = limits[key(b)];
    if (n <= d.yes) return true;
    if (n >= d.no) return false;
    bool hit = b.any([&](Move, const Board &q) {
        return !q.any([&](Move, const Board &p) { return !sustain(p, n - 1); });
    }, true);
    if (hit) d.yes = n;
    else d.no = n;
    return hit;
}

// Reduce long branches by preferring escapes that break the run soon.
// A fork records its number of branches and each check, escape and child.
std::string trace(const Board &b, int n) {
    int count = 0;
    std::string text;
    b.any([&](Move m, const Board &q) {
        for (int i = 1; i < n; ++i) {
            if (q.any([&](Move d, const Board &p) {
                if (sustain(p, i)) return false;
                ++count;
                text += " " + m.text() + " " + d.text() + " " + trace(p, i);
                return true;
            })) return false;
        }
        throw std::runtime_error("No escape from check");
    }, true);
    return std::to_string(count) + text;
}

void loadRows(std::string path, Table &rows) {
    std::ifstream input(path);
    std::string line;
    while (std::getline(input, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream text(line);
        int clock;
        if (!(text >> clock) || clock < 0 || std::count(line.begin(), line.end(), '\t') != 1)
            throw std::runtime_error("Bad response request");
        Row r{replay(text), clock, line.substr(line.find('\t') + 1)};
        if (r.plies() != 9) throw std::runtime_error("Expected a fifth attack");
        save(rows, r);
    }
    if (!input.eof()) throw std::runtime_error("Cannot read " + path);
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 4) throw std::runtime_error("Usage: check_run PLANS FIRST.tsv SECOND.tsv");
    init();
    Table rows;
    loadRows(argv[2], rows);
    loadRows(argv[3], rows);
    std::ifstream in(argv[1]);
    std::string line;
    int held = 0, longest = 0;
    while (std::getline(in, line)) {
        auto prefix = line.substr(0, line.find('\t'));
        std::istringstream text(prefix);
        Board b = replay(text);
        if (!rows.erase(key(b))) throw std::runtime_error("Unexpected circuit at " + prefix);
        ++held;
    }
    if (!in.eof() || rows.empty()) throw std::runtime_error("Missing inputs");
    for (auto &[k, r] : rows) {
        limits.clear();
        int n = 1;
        while (n <= 17 && sustain(r.b, n)) ++n;
        if (n > 17) throw std::runtime_error("Unclassified position at " + r.path);
        longest = std::max(n, longest);
        std::cout << r.tick << '\t' << r.path << '\t' << n << '\t' << trace(r.b, n) << '\n';
    }
    if (!std::cout) throw std::runtime_error("Cannot write traces");
    std::cerr << held << " circuits or mates, " << rows.size()
              << " escapes, longest deadline " << longest << '\n';
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
