// Check the compatibility-component inequalities of flip-components.md.
// Input is one bipartite block per line in short graph6 form.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>

using namespace std;

constexpr int limit = 12, size_bound = 1 << limit;
using Z = int64_t;
int n, full, adj[limit], odd[size_bound], h[size_bound], parent[limit][size_bound];
Z b[size_bound], mass[size_bound];
int bit(int x) { return __builtin_ctz(x); }
#define SUB(a, x) for (int a = (x); a; a = (a - 1) & (x))

int root(int *p, int s) {
    while (p[s] != s) {
        p[s] = p[p[s]];
        s = p[s];
    }
    return s;
}

// The same pair contributes in the graph at every common selected site.
void unite(int s, int t) {
    for (int m = s & t; m; m &= m - 1) {
        int *p = parent[bit(m)];
        int u = root(p, s), v = root(p, t);
        p[max(u, v)] = min(u, v);
    }
}

void prepare(const string &row) {
    assert(!row.empty());
    n = row[0] - 63;
    assert(2 <= n && n <= limit && int(row.size()) == 1 + (n * (n - 1) + 11) / 12);
    full = (1 << n) - 1;
    fill(adj, adj + n, 0);
    int k = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, k++)
            if ((row[1 + k / 6] - 63) >> (5 - k % 6) & 1) {
                adj[i] |= 1 << j;
                adj[j] |= 1 << i;
            }

    h[0] = 1;
    b[0] = 1;
    for (int s = 1; s <= full; s++) {
        int j = s & -s;
        odd[s] = odd[s - j] ^ adj[bit(j)];
        h[s] = (odd[s - j] & j) ? h[s - j] : -h[s - j];
        b[s] = 0;
        SUB(t, s) b[s] -= h[t] * b[s ^ t];
    }
    for (int j = 0; j < n; j++)
        iota(parent[j], parent[j] + full + 1, 0);

    // Visit a compatible triple just once, in decreasing mask order.
    // Outside s a site with an odd neighbour count may not belong to t.
    for (int s = 1; s <= full; s++) {
        int available = full & ~(odd[s] & ~s);
        SUB(t, available) {
            int u = s ^ t;
            if (s > t && t > u && (t & odd[s]) == (s & odd[t])) {
                assert(h[u] == h[s] * h[t]);
                unite(s, t);
                unite(s, u);
                unite(t, u);
            }
        }
    }
}

int main() {
    string row;
    Z graphs = 0, edges = 0, components = 0, zero = 0, mixed_zero = 0;
    while (cin >> row) {
        prepare(row);
        graphs++;
        for (int j = 0; j < n; j++) {
            int *p = parent[j], i = 1 << j;
            for (int s = 1; s <= full; s++)
                p[s] = root(p, s);
            for (int neighbors = adj[j]; neighbors; neighbors &= neighbors - 1) {
                int f = neighbors & -neighbors;
                edges++;
                fill(mass, mass + full + 1, 0);
                bool used[size_bound] = {};
                int exterior = full ^ i ^ f;
                int t = exterior;
                while (true) {
                    int s = t | f | i;
                    mass[p[s]] += h[s] * b[exterior ^ t];
                    used[p[s]] = true;
                    if (!t)
                        break;
                    t = (t - 1) & exterior;
                }
                for (int s = 1; s <= full; s++) {
                    if (!(s & i) || p[s] != s)
                        continue;
                    components++;
                    zero += mass[s] == 0;
                    mixed_zero += mass[s] == 0 && used[s];
                    if (mass[s] > 0) {
                        cerr << row << " tail " << bit(f) << " head " << j
                             << " component " << s << " mass " << mass[s] << '\n';
                        return 1;
                    }
                }
            }
        }
    }
    assert(cin.eof() && graphs > 0);
    cout << graphs << " " << edges << " " << components << " " << zero
         << " " << mixed_zero << '\n';
}
