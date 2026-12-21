// Supply just the prefixes that lead to selected non-checking moves.
// At every omitted branch, reconstruct a complete checking continuation.
// The output is a proposal for the independent Lean and Python replays.
#include "mating.hpp"

namespace {
struct Node {
    std::string reply;
    std::map<std::string,Node> attacks;

    void add(std::istringstream &in) {
        std::string d, a;
        if (!(in >> d)) throw std::runtime_error("Incomplete hint");
        if (!reply.empty() && d != reply) throw std::runtime_error("Conflicting replies");
        reply = d;
        if (in >> a) attacks[a].add(in);
    }

    void finish(const Board &b, int depth, Path &path, std::vector<Path> &lines, bool shared) const {
        if (depth < 1) throw std::runtime_error("Exceeded mating deadline");
        bool found = b.any([&](Move m, const Board &q) {
            if (m.text() != reply) return false;
            path.push_back(m);
            size_t visited = 0;
            bool moved = false;
            q.any([&](Move a, const Board &r) {
                moved = true;
                path.push_back(a);
                auto it = attacks.find(a.text());
                if (it == attacks.end()) force(r, depth - 1, path, lines);
                else {
                    ++visited;
                    it->second.finish(r, depth - 1, path, lines, shared);
                }
                path.pop_back();
                return false;
            });
            // A hint for a different board can mention an attack that is
            // no longer legal. Every actual attack still needs a response.
            if (!shared && visited != attacks.size())
                throw std::runtime_error("Illegal hinted attack");
            if (!moved) {
                if (!q.check()) throw std::runtime_error("Stalemate");
                lines.push_back(path);
            }
            path.pop_back();
            return true;
        });
        if (!found) throw std::runtime_error("Illegal or missing reply " + reply);
    }
};

struct Start {
    int turns;
    Node root;
    bool shared = false;
};

std::map<std::string,Start> read(const std::string &file) {
    std::ifstream input(file);
    std::map<std::string,Start> starts;
    std::string line;
    Start *current = nullptr;
    while (std::getline(input, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.starts_with("start\t")) {
            const auto sep = line.find('\t', 6);
            int n = std::stoi(line.substr(6, sep - 6));
            if (sep == line.npos || n < 1 || n > 20 || std::to_string(n) != line.substr(6, sep - 6))
                throw std::runtime_error("Expected 1 to 20 defender turns");
            auto [it, fresh] = starts.emplace(line.substr(sep + 1), Start{n,{}});
            if (!fresh) throw std::runtime_error("Duplicate start");
            current = &it->second;
        } else if (line.starts_with("also\t")) {
            if (!current || current->root.reply.empty()) throw std::runtime_error("Missing source plan");
            auto [it, fresh] = starts.emplace(line.substr(5), *current);
            if (!fresh) throw std::runtime_error("Duplicate start");
            it->second.shared = true;
            current = &it->second;
        } else {
            if (!current || current->shared || !line.starts_with("play ")) throw std::runtime_error("Expected hint");
            std::istringstream in(line.substr(5));
            current->root.add(in);
        }
    }
    if (!input.eof() || starts.empty()) throw std::runtime_error("Missing guides");
    return starts;
}
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: guided INPUT GUIDES");
    init();
    auto starts = read(argv[2]);
    std::ifstream input(argv[1]);
    std::string row;
    size_t index = 0;
    std::set<std::string> found;
    while (std::getline(input, row)) {
        if (!row.empty() && row.back() == '\r') row.pop_back();
        const size_t i = index++;
        auto it = starts.find(row);
        if (it == starts.end()) continue;
        if (!found.insert(row).second) throw std::runtime_error("Repeated input");
        std::istringstream in(row.substr(row.find('\t') + 1));
        Board b = replay(in);
        if (b.turn != black) throw std::runtime_error("Expected Black turn");
        Path path;
        std::vector<Path> lines;
        it->second.root.finish(b, it->second.turns, path, lines, it->second.shared);
        std::cout << proof(i, b, lines);
    }
    if (!input.eof() || found.size() != starts.size()) throw std::runtime_error("Missing start");
    if (!std::cout) throw std::runtime_error("Incomplete plans");
    std::cerr << found.size() << " wins among " << index << " requests\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
