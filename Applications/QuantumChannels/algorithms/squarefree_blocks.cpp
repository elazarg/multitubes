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
#ifdef RANK_FIVE
constexpr int N = 18;
#else
constexpr int N = 16;
#endif
constexpr int K = 1 << N;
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
// Expand the reciprocal by partitions of the first colour. The largest
// absolute partition sums are 541 and 4683 for five and six sites.
// The respective intermediate bounds are 541*11^10 and 4683*13^7.
#ifdef SIX_TERMINALS
constexpr int left_count = 6, max_layered = 13;
const string fast_option = "--six", audit_option = "--audit-six";
#else
constexpr int left_count = 5, max_layered = 15;
const string fast_option = "--five", audit_option = "--audit-five";
#endif
constexpr int width = 1 << left_count;
bool layered = false, audit = false, reserve = false;
struct Term {
    int coefficient;
    int factor[width];
};
vector<Term> terms[width];
void make_terms(int mask, int free, vector<int> &blocks, int scale) {
    if (!free) {
        Term t;
        t.coefficient = scale * sign(mask);
        for (int r = 0; r < width; ++r) {
            t.factor[r] = 1;
            for (int a : blocks)
                t.factor[r] += 2 * __builtin_parity(a & r);
        }
        terms[mask].push_back(t);
        return;
    }
    int first = free & -free;
    SUB(x, free) if (x & first) {
        blocks.push_back(x);
        make_terms(mask, free ^ x, blocks, -scale * int(blocks.size()));
        blocks.pop_back();
    }
}
void partition_coefficients() {
    assert(n >= left_count && n <= max_layered);
    for (int i = 0; i < n; ++i)
        assert(!(adj[i] & (i < left_count ? (width - 1) : full ^ (width - 1))));
    static bool initialized = false;
    if (!initialized) {
        vector<int> blocks;
        for (int a = 0; a < width; ++a)
            make_terms(a, a, blocks, 1);
        initialized = true;
    }
    Z product[1 << (N-left_count)];
    fill(b, b + full + 1, 0);
    for (int a = 0; a < width; ++a) {
        for (const auto &t : terms[a]) {
            b[a] += product[0] = t.coefficient;
            for (int i = left_count; i < n; ++i) {
                Z k = t.factor[adj[i]];
                int len = 1 << (i - left_count);
                for (int j = 0; j < len; ++j)
                    b[a + width*(len+j)] += product[len+j] = product[j] * k;
            }
        }
    }
}
// Subset s keeps its basis, inverse column and group check if its
// induced graph did not change. A changed edge outside s acts by at
// most a local Z on a site where no column entry has an X component.
bool validated[K];
int previous[N], last_order;
void layered_basis() {
    partition_coefficients();
    int changed[width] = {};
    for (int a = 1; a < width; ++a)
        changed[a] = changed[a & (a-1)] | (adj[bit(a)] ^ previous[bit(a)]);
    for (int s = 1; s <= full; ++s) {
        int t = s & (s - 1);
        odd[s] = odd[t] ^ adj[bit(s)];
        h[s] = (odd[t] & s & -s) ? h[t] : -h[t];
        if (n != last_order || (s & changed[s & (width - 1)])) {
            basis(s);
            inverse_column[s].clear();
            validated[s] = false;
        }
    }
    copy(adj, adj + n, previous);
    last_order = n;
}
bool solve() {
    base[0] = {{0, 1}};
    h[0] = 1;
    b[0] = 1;
    added.clear();
    epoch = 0;
    fill(begin(seen), end(seen), 0);
    if (layered) {
        layered_basis();
    } else {
        for (int s = 1; s <= full; s++) {
            inverse_column[s].clear();
            int t = s & (s - 1);
            odd[s] = odd[t] ^ adj[bit(s)];
            h[s] = (odd[t] & s & -s) ? h[t] : -h[t];
            // The absolute sum is bounded by the ordered Bell number on 18 letters.
            Z val = 0;
            SUB(x, s) val -= h[x] * b[s ^ x];
            b[s] = val;
            basis(s);
        }
    }
    for (int s = 0; s <= full; s++)
        res[s] = b[full ^ s] + (reserve ? h[s] - (s ? 0 : full + 1) : 0);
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
    auto add = [&](Z q, const Column &c, int support) {
        assert(q > 0 && q < (Z(1) << 48));
        tick++;
        for (auto [x, v] : c) {
            assert(x >= 0 && !(x & ~support) && mark[x] != tick && abs(v) == 1);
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
        if (res[s]) {
            if (layered && !audit && validated[s]) {
                assert(res[s] > 0 && res[s] < (Z(1) << 48));
                for (auto [x, v] : base[s])
                    sumval[x] += res[s] * v;
            } else {
                add(res[s], base[s], s);
                validated[s] = true;
            }
        }
    for (auto &[q, c] : added)
        add(q, c, full);
    // Put back each reserved column explicitly before checking the convolution.
    if (reserve)
        for (int s = 1; s <= full; ++s)
            add(1, {{0, 1}, {s, -h[s]}}, full);
    if (layered) {
        for (int s = 0; s <= full; ++s)
            assert(sumval[full ^ s] == b[s]);
        if (!audit)
            return;
    }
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
int main(int argc, char **argv) {
    audit = argc == 2 && string(argv[1]) == audit_option;
    reserve = argc == 2 && string(argv[1]) == "--reserve";
    assert(argc == 1 || audit || reserve || (argc == 2 && string(argv[1]) == fast_option));
    bool fast = argc == 2 && !reserve;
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
            layered = fast && iter == 0;
            if (!layered)
                last_order = 0;
            if (solve()) {
                assert(!audit || layered);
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
