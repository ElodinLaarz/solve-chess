// Propose defender moves that return to an existing part of the book.
// The Lean checker closes the whole graph, including the helpers, at once.
#include "book.hpp"

namespace {
using Index = std::unordered_map<Key, int, Hash>;
Index local, requests;
Table earlier, helpers;

bool accepts(const Index &index, const Board &b, int n) {
    auto it = index.find(key(b));
    return it != index.end() && it->second <= n;
}

bool back(const Board &p, int n) {
    return p.any([&](Move m, const Board &q) {
        return accepts(local, q, tick(p, m, n)) || mate(q);
    });
}

void include(const Table &rows, bool allClocks = false) {
    for (auto &[k, r] : rows)
        if (!local.emplace(k, allClocks ? 0 : r.tick).second)
            throw std::runtime_error("Duplicate local key");
}

// Reconstruct the internal rows, with no changes to the retained exits.
void prepare(const std::string &stem) {
    load(stem + "-joint-book.tsv");
    earlier = home;
    earlier.insert(orig.begin(), orig.end());
    std::ifstream plan(stem + "-revised.plan");
    std::string line, action;
    while (std::getline(plan, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream in(line);
        in >> action;
        if (action == "use") continue;
        if (action == "add") {
            int n;
            if (!(in >> n) || std::count(line.begin(), line.end(), '\t') != 2)
                throw std::runtime_error("Expected a timed addition");
            save(earlier, {replay(in), n, line.substr(line.rfind('\t') + 1)});
            continue;
        }
        auto k = key(replay(in));
        if (action == "skip" && (earlier.erase(k) || old.erase(k))) continue;
        if (action == "derive" && old.contains(k)) {
            earlier.insert(old.extract(k));
            continue;
        }
        throw std::runtime_error("Unexpected plan instruction " + line);
    }
    if (!plan.eof()) throw std::runtime_error("Missing plan");
    include(old);
    include(guard, true);
    include(earlier);
}

// For a combined book the retained local rows already include all
// earlier stages. Keep existing requests available during the search.
void family(const std::string &stem) {
    std::ifstream graph(stem + "-graph.tsv"), guards(stem + "-guard.txt");
    std::string line, stage;
    int n;
    while (std::getline(graph, line)) {
        std::istringstream in(line);
        if (!(in >> stage >> n) || !local.emplace(key(replay(in)), n).second)
            throw std::runtime_error("Bad graph row");
    }
    while (std::getline(guards, line)) {
        std::istringstream in(line);
        if (!local.emplace(key(replay(in)), 0).second) throw std::runtime_error("Duplicate guard");
    }
    if (!graph.eof() || !guards.eof()) throw std::runtime_error("Missing family rows");
}

std::vector<Row> read(const std::string &fileName) {
    std::ifstream file(fileName);
    std::string line;
    std::vector<Row> rows;
    while (std::getline(file, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        std::istringstream in(line);
        int n;
        if (!(in >> n) || n < 0 || n >= 150 || std::count(line.begin(), line.end(), '\t') != 1)
            throw std::runtime_error("Expected clock and path separated by a tab");
        auto b = replay(in);
        if (b.turn != black || !requests.emplace(key(b), n).second)
            throw std::runtime_error("Bad request");
        rows.push_back({b, n, line.substr(line.find('\t')+1)});
    }
    if (!file.eof() || rows.empty()) throw std::runtime_error("Missing requests");
    return rows;
}

// A helper must handle every legal attack. It may rely on an original
// request since even a removed request will have a verified local reply.
bool bridge(const Row &r) {
    return r.b.any([&](Move d, const Board &q) {
        if (local.contains(key(q))) return false;
        int j = tick(r.b, d, r.tick);
        bool escape = q.any([&](Move m, const Board &p) {
            int n = tick(q, m, j);
            return !accepts(requests, p, n) && !back(p, n);
        });
        if (escape) return false;
        save(helpers, r.next(d, q));
        return true;
    });
}
} // namespace

int main(int argc, char **argv) try {
    bool combined = argc == 3 && std::string(argv[2]) == "--family";
    if (argc != 2 && !combined) throw std::runtime_error("Usage: returns STEM [--family]");
    init();
    if (combined) family(argv[1]);
    else prepare(argv[1]);
    auto rows = read(std::string(argv[1]) + (combined ? "-open.tsv" : "-after-threats.tsv"));
    int direct = 0;
    for (auto &r : rows) {
        if (back(r.b, r.tick)) ++direct;
        else bridge(r);
    }
    include(helpers);
    output(earlier, "local");
    output(guard, "guard");
    output(helpers, "helper");
    int count = 0;
    for (auto &r : rows) if (back(r.b, r.tick)) {
        ++count;
        std::cout << "White\treturn\t" << r.tick << "\t" << r.path << "\n";
    }
    std::cerr << argv[1] << ": " << direct << " direct, " << count - direct
              << " via " << helpers.size() << " helpers, " << rows.size() - count << " left\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
