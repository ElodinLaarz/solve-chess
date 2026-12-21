// Follow checks with one surviving response. All alternatives need a
// complete mating tree. Multiple roots may then share a single Black turn.
// The independent replays verify the proposed plan and all its clocks.
#include "mating.hpp"
#include <unordered_set>

namespace {
constexpr int sideDepth = 5;
constexpr int maxChecks = 8;
struct Source {
    size_t row;
    int clock;
    Path steps;
};
using Group = std::vector<Source>;
std::vector<Row> rows;
std::unordered_set<Key,Hash> input;
std::map<Key,Group> groups;
std::map<size_t,Path> closed;

int material(const Board &b) {
    int net = 0;
    for (int j = 1; j <= 5; ++j)
        net += price[j] * (std::popcount(b.piece[j] & b.side[black]) -
                           std::popcount(b.piece[j] & b.side[white]));
    return net;
}

struct Search {
    size_t row;
    int fuel = 500;
    Path path;
    std::vector<Key> checks;

    void record() {
        auto [it, fresh] = closed.emplace(row,path);
        if (!fresh && it->second.size() > path.size()) it->second = path;
    }

    void visit(const Board &b, int clock) {
        if (checks.size() == maxChecks || fuel <= 0) return;
        b.any([&](Move d, const Board &q) {
            const Key k = key(q);
            if (std::find(checks.begin(),checks.end(),k) != checks.end()) {
                path.push_back(d);
                record();
                path.pop_back();
                return false;
            }
            int count = 0;
            Move escape{};
            Board next;
            bool many = q.any([&](Move a, const Board &p) {
                if (rush(p,sideDepth,true)) return false;
                escape = a;
                next = p;
                return ++count > 1;
            });
            if (many) return false;

            path.push_back(d);
            if (!count) record();
            else if (!mate(next)) {
                --fuel;
                const int t = tick(q,escape,tick(b,d,clock));
                const int net = material(next);
                path.push_back(escape);
                if (net >= -1 && !input.contains(key(next))) {
                    auto &g = groups[key(next)];
                    // Keep just one route from the same source.
                    if (g.empty() || g.back().row != row) g.push_back({row,t,path});
                    else if (g.back().steps.size() > path.size()) g.back() = {row,t,path};
                }
                if (net >= -4) {
                    checks.push_back(k);
                    visit(next,t);
                    checks.pop_back();
                }
                path.pop_back();
            }
            path.pop_back();
            return fuel <= 0;
        },true);
    }
};

// Rebuild the evidence for every unchosen response, including on the
// final check. An odd length ends in a mate, repetition or forced win.
// An even length leaves a request after the specified final response.
std::vector<Path> expand(Board b, const Path &steps) {
    std::vector<Path> lines;
    Path path;
    std::set<Key> seen;
    for (size_t j = 0; j < steps.size(); j += 2) {
        b.apply(steps[j]);
        path.push_back(steps[j]);
        if (!seen.insert(key(b)).second || mate(b)) {
            lines.push_back(path);
            break;
        }
        b.any([&](Move a, const Board &q) {
            if (j+1 < steps.size() && a.text() == steps[j+1].text()) return false;
            path.push_back(a);
            force(q,sideDepth,path,lines);
            path.pop_back();
            return false;
        });
        if (j+1 == steps.size()) break;
        b.apply(steps[j+1]);
        path.push_back(steps[j+1]);
    }
    return lines;
}

Board endpoint(const Source &x) {
    Board p = rows[x.row].b;
    for (Move m : x.steps) p.apply(m);
    return p;
}

// Search preferences only. A higher material score is never evidence of
// a non-loss. Never publish a group that replaces fewer than two roots.
bool promising(const Board &p) {
    return p.any([](Move, const Board &q) {
        return material(q) >= 1 && balanced(q) && !rush(q,3);
    });
}

void write(std::ostream &extra) {
    std::set<size_t> used;
    for (auto &[i,path] : closed) {
        used.insert(i);
        std::cout << proof(i,rows[i].b,expand(rows[i].b,path));
    }
    std::vector<Group *> candidates;
    for (auto &[k,g] : groups)
        if (g.size() >= 2 && promising(endpoint(g.front()))) candidates.push_back(&g);
    std::stable_sort(candidates.begin(),candidates.end(),[](const Group *a, const Group *b) {
        return a->size() > b->size();
    });
    size_t added = 0;
    for (auto *g : candidates) {
        std::erase_if(*g, [&](const Source &s) { return used.contains(s.row); });
        if (g->size() < 2) continue;
        const auto &first = *std::min_element(g->begin(),g->end(),[](const Source &a, const Source &b) {
            return a.clock < b.clock;
        });
        extra << first.clock << '\t' << rows[first.row].path << text(first.steps) << '\n';
        std::cout << "keep " << rows.size() + added++ << '\n';
        for (const auto &s : *g) {
            used.insert(s.row);
            std::cout << "reply " << s.row << " " << s.steps[0].text() << '\n';
            if (s.steps.size() > 2)
                std::cout << "via" << text(Path(s.steps.begin()+1, s.steps.end()-1)) << '\n';
            for (const auto &p : expand(rows[s.row].b,s.steps))
                std::cout << "via" << text(Path(p.begin()+1,p.end())) << '\n';
        }
    }
    std::cerr << closed.size() << " independent, " << used.size()-closed.size()
              << " sources for " << added << " new requests\n";
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: converge INPUT EXTRA");
    init();
    std::ifstream in(argv[1]);
    std::string line;
    while (std::getline(in,line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream src(line);
        int n;
        if (std::count(line.begin(),line.end(),'\t') != 1 || !(src >> n) || n < 0 || n >= 99)
            throw std::runtime_error("Invalid request");
        Board b = replay(src);
        if (b.turn != black || !input.insert(key(b)).second)
            throw std::runtime_error("Expected distinct Black turns");
        rows.push_back({b,n,line.substr(line.find('\t')+1)});
    }
    if (!in.eof() || rows.empty()) throw std::runtime_error("Missing requests");
    for (size_t i = 0; i < rows.size(); ++i)
        Search{i,500,{},{}}.visit(rows[i].b,rows[i].tick);
    std::ofstream extra(argv[2]);
    write(extra);
    extra.close();
    if (!std::cout || !extra) throw std::runtime_error("Incomplete plan");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
