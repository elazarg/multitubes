// Partition lattice edges indexed by the two parts being merged.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Word = uint64_t;
using Part = vector<int>;
struct Family {
    int n, full;
    vector<Part> ps;
    map<Part, int> id;
    vector<Word> pairs;
    map<pair<int, int>, vector<pair<int, int>>> links;
    void gen(int u, Part &p) {
        if (!u) {
            id[p] = ps.size();
            ps.push_back(p);
            return;
        }
        for (int s = u; s; s = (s - 1) & u)
            if (s & (u & -u)) {
                p.push_back(s);
                gen(u ^ s, p);
                p.pop_back();
            }
    }
    explicit Family(int n) : n(n), full((1 << n) - 1), pairs(full + 1) {
        Part p;
        gen(full, p);
        for (int t = 0; t < int(ps.size()); ++t) {
            const auto &q = ps[t];
            for (int i = 0; i < int(q.size()); ++i)
                for (int j = 0; j < i; ++j) {
                    p = q;
                    p[j] |= p[i];
                    p.erase(p.begin() + i);
                    links[{q[j], q[i]}].emplace_back(t, id.at(p));
                }
        }
        for (int s = 1; s <= full; ++s) {
            int k = 0;
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < i; ++j, ++k)
                    if ((s >> i & 1) && (s >> j & 1))
                        pairs[s] |= Word(1) << k;
        }
    }
    vector<int> parent;
    int find(int i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }
    void run(const vector<int> &adj) {
        vector<int> odd(full + 1), h(full + 1, 1);
        for (int s = 1; s <= full; ++s) {
            int i = __builtin_ctz(s), r = s & (s - 1);
            odd[s] = odd[r] ^ adj[i];
            h[s] = __builtin_parity(adj[i] & r) ? h[r] : -h[r];
        }
        parent.resize(ps.size());
        iota(parent.begin(), parent.end(), 0);
        int count = int(ps.size());
        for (const auto &[st, es] : links) {
            auto [s, t] = st;
            if ((odd[s] & t) || (odd[t] & s))
                continue;
            for (auto [a, b] : es) {
                int i = find(a), j = find(b);
                if (i != j) {
                    parent[i] = j;
                    --count;
                }
            }
        }
        vector<Word> cover(ps.size());
        for (int i = 0; i < int(ps.size()); ++i)
            for (int s : ps[i])
                cover[find(i)] |= pairs[s];
        map<int, map<int, int64_t>> rows;
        for (int i = 0; i < int(ps.size()); ++i) {
            int j = find(i);
            if (cover[j] != pairs[full])
                continue;
            auto &row = rows[j];
            int64_t c = 1;
            for (int k = 1; k < int(ps[i].size()); ++k)
                c *= k;
            for (int s : ps[i])
                c *= -h[s];
            for (int s : ps[i])
                row[s] += c;
        }
        cout << count << " " << rows.size() << " " << ps.size() << '\n';
        for (const auto &[j, row] : rows) {
            cout << row.size();
            for (auto [s, v] : row)
                cout << " " << s << " " << v;
            cout << '\n';
        }
        cout.flush();
    }
};
int main(int argc, char **argv) {
    assert(argc == 2);
    int n = stoi(argv[1]);
    assert(n >= 2 && n <= 10);
    Family family(n);
    vector<int> adj(n);
    while (cin >> adj[0]) {
        for (int i = 1; i < n; ++i)
            cin >> adj[i];
        assert(cin);
        family.run(adj);
    }
}
