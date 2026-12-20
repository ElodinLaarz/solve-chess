// Find forcing replies to the outstanding sixth attacks. Only the Lean
// replay can accept the proposed wins, returns and resulting frontier.
#include "book.hpp"
#include <atomic>
#include <thread>

namespace {
using Times = std::unordered_map<Key, int, Hash>;
struct Job {
    int row;
    Move attack;
};
std::vector<Row> rows;
Times homeTimes;
std::vector<Job> jobs;
std::vector<std::string> proof;
std::atomic<size_t> cursor{0};
std::atomic<int> won[8]{}, returns{0};

// Try a general three-move mate search, then allow one non-check and
// finally only checks. A terminal stalemate never counts as mate.
bool win(const Board &p, int n, int quiet) {
    if (quiet == 0 || quiet >= n-1) return rush(p, n, quiet == 0);
    return p.any([&](Move, const Board &q) {
        bool moved = false;
        bool escaped = q.any([&](Move, const Board &r) {
            moved = true;
            return !win(r, n-1, quiet - !q.check());
        });
        return !escaped && (moved || q.check());
    });
}

// Emit paths to every terminal. At a shared position the checker can
// use whichever plan gives the shortest remaining deadline.
void emit(const Board &p, int n, int quiet, const std::string &path, std::string &out) {
    bool found = p.any([&](Move m, const Board &q) {
        size_t mark = out.size();
        bool moved = false;
        bool escaped = q.any([&](Move a, const Board &r) {
            moved = true;
            int left = quiet - !q.check();
            if (n == 1 || !win(r, n-1, left)) return true;
            emit(r, n-1, left, path + " " + m.text() + " " + a.text(), out);
            return false;
        });
        if (escaped) out.resize(mark);
        if (!moved && q.check()) out += path + " " + m.text() + "\n";
        return !escaped && (moved || q.check());
    }, quiet == 0 || n == 1);
    if (!found) throw std::runtime_error("Missing winning line");
}

void search() {
    for (;;) {
        size_t i = cursor++;
        if (i >= jobs.size()) return;
        auto [parent,a] = jobs[i];
        const Row &r = rows[parent];
        Board p = r.b;
        int k = tick(p,a,r.tick);
        p.apply(a);
        std::string label = std::to_string(parent) + " " + a.text();
        for (int n = 1; n <= 6; ++n) {
            int quiet = n <= 3 ? n-1 : (n == 4 ? 1 : 0);
            if (!win(p,n,quiet)) continue;
            ++won[n];
            emit(p,n,quiet,"win " + label + " " + std::to_string(2*n-1), proof[i]);
            break;
        }
        if (!proof[i].empty()) continue;
        p.any([&](Move d, const Board &q) {
            auto j = homeTimes.find(key(q));
            if (j == homeTimes.end() || j->second > tick(p,d,k)) return false;
            proof[i] = "back " + label + " " + d.text() + "\n";
            ++returns;
            return true;
        });
    }
}

void collect(const std::string &path) {
    Times best;
    std::ifstream in(path);
    std::string line;
    while (std::getline(in,line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        int n;
        std::istringstream moves(line);
        if (std::count(line.begin(),line.end(),'\t') != 1 || !(moves >> n) || n < 0 || n >= 99)
            throw std::runtime_error("Bad request");
        Row r{replay(moves),n,line.substr(line.find('\t')+1)};
        if (r.plies() != 9 && r.plies() != 10) throw std::runtime_error("Unexpected path length");
        if (!(r.b.turn == white ? homeTimes : best).emplace(key(r.b),n).second)
            throw std::runtime_error("Duplicate request");
        rows.push_back(r);
    }
    if (!in.eof() || homeTimes.empty()) throw std::runtime_error("Missing input");
    size_t moves = 0, early = 0;
    for (int i = 0; i < int(rows.size()); ++i) {
        auto &r = rows[i];
        if (r.b.turn != white) continue;
        r.b.any([&](Move a, const Board &p) {
            ++moves;
            int k = tick(r.b,a,r.tick);
            auto [it, fresh] = best.emplace(key(p),k);
            if (!fresh && it->second <= k) return false;
            if (!fresh) { ++early; it->second = k; }
            jobs.push_back({i,a});
            return false;
        });
    }
    size_t roots = best.size();
    std::erase_if(jobs,[&](Job j) {
        auto &r = rows[j.row];
        Board p = r.b;
        p.apply(j.attack);
        return best.at(key(p)) != tick(r.b,j.attack,r.tick);
    });
    std::cerr << homeTimes.size() << " White turns, " << moves << " attacks, "
              << early << " earlier clocks, " << roots << " distinct Black turns, "
              << jobs.size() << " new\n";
    proof.resize(jobs.size());
}
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: sixth FILE.tsv THREADS");
    int n = std::stoi(argv[2]);
    if (n <= 0 || n > 32) throw std::runtime_error("Invalid worker count");
    init();
    collect(argv[1]);
    std::vector<std::thread> workers;
    for (int j = 0; j < n; ++j) workers.emplace_back(search);
    for (auto &t : workers) t.join();
    for (auto &s : proof) std::cout << s;
    if (!std::cout) throw std::runtime_error("Cannot write proofs");
    for (int i = 1; i <= 6; ++i) std::cerr << i << " turns: " << won[i] << "\n";
    std::cerr << returns << " returns\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 2;
}
