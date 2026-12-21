// Look for exact matches with positions in already checked defenses.
// A hit is a proposal for replay, never evidence of coverage by itself.
#include "book.hpp"
#include <unordered_set>

namespace {
// The relaxed scan overestimates reuse. Even a positive match needs
// the original rights and the legal en passant moves checked separately.
bool relaxed = false;
Key indexKey(const Board &b) {
    auto k = key(b);
    if (relaxed) k.back() = b.turn;
    return k;
}

std::unordered_set<Key, Hash> closed;
std::unordered_map<Key, int, Hash> requests;
// Negative filter. Compare the entire key on every positive lookup.
std::vector<bool> present(1 << 24);
size_t bucket(const Key &k) { return Hash{}(k) & (present.size() - 1); }

// Only take the lines of independent holds. A grant or a return
// elsewhere in the same file still depends on outstanding requests.
void readPlans(const std::string &roots, const std::string &plan) {
    std::ifstream file(roots), paths(plan);
    std::vector<std::string> starts;
    std::string row;
    while (std::getline(file, row)) starts.push_back(row);
    Board root;
    size_t count = 0;
    bool active = false;
    while (std::getline(paths, row)) {
        std::istringstream in(row);
        std::string tag;
        in >> tag;
        if (tag == "hold") {
            size_t id;
            if (!(in >> id)) throw std::runtime_error("Missing start");
            std::istringstream start(starts.at(id));
            int n;
            if (!(start >> n)) throw std::runtime_error("Missing clock");
            root = replay(start);
            if (root.turn != black) throw std::runtime_error("Wrong turn");
            closed.insert(indexKey(root));
            ++count;
            active = true;
        } else if (tag == "line" && active) {
            Board b = root;
            std::string word;
            while (in >> word) {
                Board next;
                if (!b.any([&](Move m, const Board &q) {
                    if (m.text() != word) return false;
                    next = q;
                    return true;
                })) throw std::runtime_error("Bad path");
                b = next;
                closed.insert(indexKey(b));
            }
        } else {
            active = false;
        }
    }
    if (!file.eof() || !paths.eof() || !count) throw std::runtime_error("Missing input");
    std::cerr << plan << " " << count << " holds, " << closed.size() << " distinct keys so far\n";
}

void scan(const std::string &file) {
    std::ifstream input(file);
    std::string row;
    std::vector<std::pair<Board, int>> roots;
    while (std::getline(input, row)) {
        std::istringstream in(row);
        int n;
        if (!(in >> n) || n < 0) throw std::runtime_error("Missing clock");
        Board b = replay(in);
        auto k = indexKey(b);
        auto [it, fresh] = requests.emplace(k, n);
        if (b.turn != black || (!relaxed && !fresh))
            throw std::runtime_error("Expected distinct Black turns");
        if (!fresh) it->second = std::min(it->second, n);
        roots.emplace_back(b, n);
        present[bucket(k)] = true;
    }
    if (!input.eof() || roots.empty()) throw std::runtime_error("Missing requests");
    for (const auto &k : closed) present[bucket(k)] = true;

    size_t moves = 0, hits = 0, same = 0, mixed = 0;
    for (size_t i = 0; i < roots.size(); ++i) {
        const auto &[b, n] = roots[i];
        if (closed.contains(indexKey(b))) {
            std::cout << "direct " << i << '\n';
            ++same;
        }
        b.any([&](Move m, const Board &q) {
            ++moves;
            auto k = indexKey(q);
            if (present[bucket(k)] && closed.contains(k)) {
                std::cout << "move " << i << " " << m.text() << '\n';
                ++hits;
                return false;
            }
            bool inside = false;
            int clock = tick(b, m, n);
            bool missing = q.any([&](Move a, const Board &p) {
                auto target = indexKey(p);
                if (!present[bucket(target)]) return true;
                if (closed.contains(target)) {
                    inside = true;
                    return false;
                }
                auto it = requests.find(target);
                return it == requests.end() || it->second > tick(q, a, clock);
            });
            if (inside && !missing) {
                std::cout << "via " << i << " " << m.text() << '\n';
                ++mixed;
            }
            return false;
        });
    }
    std::cerr << roots.size() << " requests, " << moves << " replies, " << same << " direct, "
              << hits << " after one move, " << mixed << " via all responses\n";
}
} // namespace

int main(int argc, char **argv) try {
    relaxed = argc > 1 && std::string(argv[1]) == "--placement";
    int first = relaxed ? 2 : 1;
    if (argc < first + 3 || (argc - first) % 2 != 1)
        throw std::runtime_error("Usage: inside [--placement] REQUESTS ROOTS PLAN [ROOTS PLAN ...]");
    init();
    for (int i = first + 1; i < argc; i += 2) readPlans(argv[i], argv[i+1]);
    scan(argv[first]);
    if (!std::cout) throw std::runtime_error("Incomplete output");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
