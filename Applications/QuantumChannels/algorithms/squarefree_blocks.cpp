// Read bipartite blocks in short graph6 format, produce and check signed Pauli expansions.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;
using Z = int64_t;
constexpr int N = 15, K = 1 << N;
int n, full, adj[N], odd[K], h[K];
Z b[K], res[K], sumval[K];
int bit(int x) { return __builtin_ctz(x); }
int sign(int x) { return __builtin_parity(x) ? -1 : 1; }
using Column = vector<pair<int, int>>;
Column base[K];
vector<pair<Z, Column>> added;
#define SUB(a, x) for (int a = (x); a; a = (a - 1) & (x))
// Triangular columns factor over components and glue at articulation sites.
int component(int s) {
    int a = s & -s, j = a;
    while (j) {
        int v = adj[bit(j)] & s & ~a;
        j = (j & (j - 1)) | v;
        a |= v;
    }
    return a;
}
void readgraph(string row, const vector<int> &order) {
    fill(adj, adj + n, 0);
    int k = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, k++) {
            if (((row[1 + k / 6] - 63) >> (5 - k % 6)) & 1) {
                adj[order[i]] |= 1 << order[j];
                adj[order[j]] |= 1 << order[i];
            }
        }
}
void join(Column &out, int a, int d) {
    for (auto [u, x] : base[a])
        for (auto [v, y] : base[d])
            if (!((u ^ v) & a & d))
                out.emplace_back(u | v, x * y);
}
void basis(int s) {
    auto &c = base[s];
    c.clear();
    int a = component(s);
    if (a != s) {
        join(c, a, s ^ a);
        return;
    }
    for (int i = s; i; i &= i - 1) {
        int t = i & -i;
        a = component(s ^ t);
        if (a != (s ^ t)) {
            join(c, a | t, s ^ a);
            return;
        }
    }
    c = {{0, 1}, {s, 1}};
    if (h[s] == 1) {
        SUB(x, s) {
            int y = s ^ x;
            if (y && !(odd[x] & y) && !(odd[y] & x)) {
                c.emplace_back(x, -h[x]);
                c.emplace_back(y, -h[y]);
                return;
            }
        }
        assert(false);
    }
}
// Eliminate a proposed repair in the same basis. A positive charge must
// be covered by the available multiplicity. Only deficits can decrease.
int cost[K], seen[K], epoch;
vector<int> support;
// Cache each triangular inverse column once per graph labelling. On an
// independent set the uncached recursion visits all ordered partitions.
Column inverse_column[K];
const Column &inverse(int t) {
    auto &out = inverse_column[t];
    if (out.empty()) {
        for (auto [u, x] : base[t])
            if (u != t)
                inverse(u);
        static int weight[K];
        weight[t] = 1;
        for (auto [u, x] : base[t])
            if (u != t)
                for (auto [a, v] : inverse_column[u])
                    weight[a] -= x * v;
        int a = t;
        while (true) {
            if (weight[a]) {
                out.emplace_back(a, weight[a]);
                weight[a] = 0;
            }
            if (!a)
                break;
            a = (a - 1) & t;
        }
    }
    return out;
}
void invert(int t, int v) {
    for (auto [a, x] : inverse(t)) {
        if (seen[a] != epoch) {
            support.push_back(a);
            cost[a] = 0;
            seen[a] = epoch;
        }
        cost[a] += v * x;
    }
}
bool spend(const Column &c, int target) {
    ++epoch;
    support.clear();
    for (auto [u, y] : c)
        invert(u, y);
    if (seen[target] != epoch || cost[target] >= 0)
        return false;
    Z q = 1 + (-res[target] - 1) / (-cost[target]);
    for (int s : support)
        if (cost[s] > 0) {
            if (res[s] < cost[s])
                return false;
            q = min(q, res[s] / cost[s]);
        }
    added.emplace_back(q, c);
    for (int s : support)
        res[s] -= q * cost[s];
    return true;
}
bool repair(int target) {
    // First try two generators with an arbitrary second support.

    SUB(y, full) if (y != target && ((target & odd[y]) == (y & odd[target]))) {
        for (int s : {1, -1}) {
            if (h[target] == -1 && h[y] == s)
                continue;
            if (spend({{0, 1}, {target, -1}, {y, s}, {target ^ y, -s}}, target))
                return true;
        }
    }
    // Then try full spaces of even cuts on supersets.
    int freebits = full ^ target, extra = 0;
    do {
        int t = target | extra;
        if (!((odd[target] & extra) | (odd[extra] & target))) {
            vector<int> kernel = {0};
            SUB(x, t) if (!(odd[x] & (t ^ x)) && !(odd[t ^ x] & x)) kernel.push_back(x);
            int pivots = 0;
            for (int x : kernel)
                if (!(pivots & x))
                    pivots |= x & -x;
            assert((1u << __builtin_popcount(pivots)) == kernel.size());
            SUB(f, pivots) {
                Column c;
                for (int x : kernel)
                    c.emplace_back(x, sign(f & x));
                if (spend(c, target))
                    return true;
            }
        }
        extra = (extra - freebits) & freebits;
    } while (extra);
    return false;
}
bool solve() {
    base[0] = {{0, 1}};
    h[0] = 1;
    b[0] = 1;
    added.clear();
    epoch = 0;
    for (int s = 0; s <= full; s++)
        inverse_column[s].clear();
    fill(begin(seen), end(seen), 0);
    for (int s = 1; s <= full; s++) {
        int t = s & (s - 1);
        odd[s] = odd[t] ^ adj[bit(s)];
        h[s] = (odd[t] & s & -s) ? h[t] : -h[t];
        // The absolute sum is bounded by the ordered Bell number on 15 letters.
        Z val = 0;
        SUB(x, s) val -= h[x] * b[s ^ x];
        b[s] = val;
        basis(s);
    }
    for (int s = 0; s <= full; s++)
        res[s] = b[full ^ s];
    for (int s = full; s; s--)
        if (res[s])
            for (auto [t, v] : base[s])
                if (t != s)
                    res[t] -= v * res[s];
    assert(res[0] == 0);
    while (true) {
        int target = 0;
        for (int s = 1; s <= full; s++)
            if (res[s] < 0 && __builtin_popcount(s) > __builtin_popcount(target))
                target = s;
        if (!target)
            return true;
        if (!repair(target))
            return false;
    }
}
// Check the output directly. Nothing about the search strategy or
// the success of earlier graphs is needed for this test.
void check() {
    fill(sumval, sumval + full + 1, 0);
    int mark[K] = {}, tick = 0, sigma[K];
    auto add = [&](Z q, const Column &c) {
        assert(q > 0 && q < (Z(1) << 48));
        tick++;
        for (auto [x, v] : c) {
            assert(x >= 0 && x <= full && mark[x] != tick && abs(v) == 1);
            mark[x] = tick;
            sigma[x] = v;
            assert(abs(sumval[x]) < (Z(1) << 60));
            sumval[x] += q * v;
        }
        assert(mark[0] == tick && sigma[0] == 1);
        for (auto [x, v] : c)
            for (auto [y, w] : c) {
                assert(mark[x ^ y] == tick && sigma[x ^ y] == v * w);
                assert((x & odd[y]) == (y & odd[x]));
            }
    };
    for (int s = 0; s <= full; s++)
        if (res[s])
            add(res[s], base[s]);
    for (auto &[q, c] : added)
        add(q, c);
    // Regenerate the signs by induced edge counts. Check the defining
    // reciprocal convolution on the summed stabilizer coefficients.
    for (int s = 0; s <= full; s++) {
        int deg = 0, neighbors = 0;
        for (int r = s; r; r &= r - 1) {
            int a = adj[bit(r)];
            deg += __builtin_popcount(s & a);
            neighbors ^= a;
        }
        assert(odd[s] == neighbors);
        assert(h[s] == ((__builtin_popcount(s) + deg / 2) % 2 ? -1 : 1));
        assert(sumval[full ^ s] >= 0 && sumval[full ^ s] < (Z(1) << 48));
        Z value = sumval[full ^ s];
        SUB(t, s) value += h[t] * sumval[full ^ s ^ t];
        assert(value == int(!s));
    }
}
int main() {
    string row;
    int total = 0, changes = 0, needed = 0;
    while (cin >> row) {
        n = row[0] - 63;
        assert(4 <= n && n <= N);
        full = (1 << n) - 1;
        assert(row.size() == size_t(1 + (n * (n - 1) + 11) / 12));
        for (int c : row)
            assert(63 <= c && c <= 126);
        vector<int> order(n);
        iota(order.begin(), order.end(), 0);
        bool ok = false;
        // Deterministic relabellings only change the order of the heuristic search.
        for (int iter = 0; iter < 2 * n; iter++) {
            readgraph(row, order);
            if (solve()) {
                check();
                ok = true;
                changes += iter != 0;
                needed += !added.empty();
                break;
            }
            if (iter == n - 1)
                reverse(order.begin(), order.end());
            else
                rotate(order.begin(), order.begin() + 1, order.end());
        }
        if (!ok) {
            cerr << "Unresolved graph " << row << endl;
            return 1;
        }
        ++total;
    }
    assert(cin.eof() && total > 0);
    cout << total << " certificates, " << needed << " with additional columns, " << changes
         << " reordered" << endl;
}
