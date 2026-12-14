// Integer Pauli product certificates grouped by the right sites meeting
// each active terminal set evenly. See squarefree-flow.md.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <immintrin.h>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Wide = __int128_t;
#ifdef FLOW_SIX
constexpr int states = 64, partitions = 203;
using Z = Wide;
#else
constexpr int states = 32, partitions = 52;
using Z = int64_t;
#endif
#define SUB(i, x) for (int i = (x); i >= 0; i = i ? ((i - 1) & (x)) : -1)
int pc(int a) { return __builtin_popcount(a); }
int sign(int a) { return __builtin_parity(a) ? -1 : 1; }
int n, R, D[26], I[states], O[states], E[states];
struct Part {
    vector<int> blocks;
    int fac;
};
vector<Part> parts[states];
void init() {
    parts[0].push_back({{}, 1});
    for (int t = 1; t < states; t++) {
        int bit = t & -t;
        for (auto a : parts[t ^ bit]) {
            a.fac *= -1;
            for (int &b : a.blocks) {
                b |= bit;
                parts[t].push_back(a);
                b ^= bit;
            }
            a.blocks.push_back(bit);
            a.fac *= -int(a.blocks.size());
            parts[t].push_back(a);
        }
    }
}
// Compress a subset of a to consecutive bits, or undo that operation.
int take(int m, int a) { return _pext_u32(m, a); }
int put(int m, int a) { return _pdep_u32(m, a); }
int xr(int s) {
    int y = 0;
    for (int j = s; j; j &= j - 1)
        y ^= D[__builtin_ctz(j)];
    return y;
}
// Split the anchor after moving to a member of the same group.
// Find two nonempty terminal parts with even crossing degrees.
struct Cut {
    int t, x, c;
};
Cut findcut(int a, int o, const vector<int> &group) {
    Cut ans = {-1, 0, 0};
    for (int w : group) {
        int b = w | o;
        SUB(x, a ^ (a & -a)) if (x && !(w & O[x])) {
            int fixed = O[x] & o;
            SUB(d, w) {
                int c = d | fixed;
                if (!(xr(b ^ c) & x) && !(xr(c) & (a ^ x))) {
                    if (sign(x) * sign(c & ~O[x]) < 0)
                        return {b, x, c};
                    if (ans.t < 0)
                        ans = {b, x, c};
                }
            }
        }
    }
    return ans;
}
// One summand in the partition formula after changing to I+K on
// sites missing a. table builds all subset products, all sums them.
struct Factor {
    int d[26];
    Factor(int a, const Part &u) {
        for (int i = 0; i < n; i++) {
            int b = 1 << i;
            d[i] = !(I[a] & b);
            for (int x : u.blocks)
                d[i] += 2 * bool(O[x] & b);
        }
    }
    template <typename T> void table(vector<T> &v, int mask, T start) {
        int len = 1;
        v.resize(1 << pc(mask));
        v[0] = start;
        for (; mask; mask &= mask - 1) {
            int d0 = d[__builtin_ctz(mask)];
            for (int j = 0; j < len; j++)
                v[j + len] = v[j] * d0;
            len *= 2;
        }
    }
    template <typename T> T all(int mask, T start) {
        for (; mask; mask &= mask - 1)
            start *= 1 + d[__builtin_ctz(mask)];
        return start;
    }
};
// For each active terminal set, index the subsets of E by the XOR
// of their projected neighbourhoods. The first in each group is its anchor.
struct Node {
    vector<int> bucket[states], keys, idx;
    int base[states], shift;
    vector<Z> val, cycle;
    void init(int a) {
        keys.clear();
        for (auto &q : bucket)
            q.clear();
        int N = 1 << pc(E[a]);
        idx.resize(N);
        for (int i = 0; i < N; i++) {
            int m = put(i, E[a]), key = xr(m) & a;
            if (bucket[key].empty()) {
                keys.push_back(key);
                base[key] = m;
            }
            bucket[key].push_back(m);
            idx[i] = key;
        }
        int j = 0;
        for (int b : keys)
            num[b] = j++;
        for (int &z : idx)
            z = num[z];
        shift = pc(R ^ E[a]);
        val.assign(j << shift, 0);
        cycle.assign(1 << pc(E[a] | I[a]), 0);
    }
    int num[states];
};
Node nodes[states];
vector<Wide> rightcost;
vector<int> rightidx;
void pay(int m, Wide v) {
    if (!v)
        return;
    if (!rightcost[m])
        rightidx.push_back(m);
    rightcost[m] += v;
}
vector<Z> entry;
vector<int> pending[states];
vector<Z> added[states];
// Add one side of a split. Each newly isolated site in c uses
// -K_j = I - (I+K_j). Transfer each resulting term to its anchor
// immediately, charging its absolute weight before any cancellations.
void add(int x, int c, int m, Z q) {
    int iso = I[x] & c;
    int fixed = m | (c ^ iso);
    if (pc(x) == 1) {
        SUB(l, iso) {
            pending[x].push_back(fixed | l);
            added[x].push_back(sign(l) * q);
        }
        return;
    }
    Node &nd = nodes[x];
    int e = E[x] & c;
    int key = nd.idx[take(e, E[x])];
    int j = take(fixed, R ^ E[x]) | (key << nd.shift);
    int cyc = e ^ nd.base[nd.keys[key]];
    SUB(l, iso) {
        nd.val[j | take(l, R ^ E[x])] += sign(l) * q;
        if (cyc)
            nd.cycle[take(m | l | cyc, I[x] | E[x])] += q;
    }
}
vector<Z> v, w;
int fail, diag;
// val stores the signed sum in each group. cycle collects the payments
// for moving between members, summed over the odd sites.
bool layer(int a) {
    auto &nd = nodes[a];
    int e = E[a], o = O[a], iso = I[a];
    int cm = e | iso;
    for (auto &u : parts[(states - 1) ^ a]) {
        Factor f(a, u);
        f.table(v, e, Z(sign(a)));
        f.table(w, R ^ e, Z(u.fac));
        Z sum[states] = {};
        Z total = f.all(o, Z(u.fac));
        // Sum the even-site factors with their signs, keeping the
        // odd and isolated factors common to the whole group.
        for (int j = 0; j < (int)v.size(); j++) {
            int k = nd.idx[j];
            sum[k] += sign(j) * v[(v.size() - 1) ^ j];
        }
        for (int key : nd.keys) {
            Z z = sum[nd.num[key]];
            Z *buf = nd.val.data() + (nd.num[key] << nd.shift);
            if (z)
                for (int i = 0; i < (int)w.size(); i++)
                    buf[i] += z * w[(w.size() - 1) ^ i];
        }
        // The two factors sign(a) cancel. The unsigned initial weights
        // are nonnegative after summing over partitions.
        f.table(w, iso, total * sign(a));
        for (int i = 0; i < (int)v.size(); i++) {
            int key = nd.keys[nd.idx[i]];
            int b = put(i, e) ^ nd.base[key];
            if (!b)
                continue;
            Z z = v[(v.size() - 1) ^ i];
            for (int j = 0; j < (int)w.size(); j++)
                nd.cycle[take(b | put(j, iso), cm)] += z * w[(w.size() - 1) ^ j];
        }
    }
    SUB(od, o) for (int key : nd.keys) {
        Cut cut = {-2, 0, 0};
        Z *buf = nd.val.data() + (nd.num[key] << nd.shift);
        SUB(m, iso) {
            Z d = buf[take(od | m, R ^ e)];
            pay(m, d < 0 ? Wide(d) : -Wide(d));
            if (d <= 0)
                continue;
            if (cut.t == -2)
                cut = findcut(a, od, nd.bucket[key]);
            if (cut.t < 0) {
                fail = a;
                return false;
            }
            int b = nd.base[key] ^ cut.t ^ od;
            assert(cut.x && cut.x != a && !(cut.x & ~a));
            assert(!(cut.c & ~cut.t) && !(cut.t & ~(e | od)) && (cut.t & o) == od);
            assert((xr(b) & a) == 0 && !(b & ~e));
            assert(!(xr(cut.c) & (a ^ cut.x)) && !(xr(cut.t ^ cut.c) & cut.x));
            assert(!((cut.t ^ cut.c) & O[cut.x]) && !(cut.c & O[a ^ cut.x]));
            if (b)
                nd.cycle[take(b | m, cm)] += d;
            add(cut.x, cut.c, m, d);
            add(a ^ cut.x, cut.t ^ cut.c, m, d);
        }
    }
    SUB(m, iso) SUB(c, e) if (c) {
        Z z = nd.cycle[take(m | c, cm)];
        assert(z >= 0);
        if (z)
            assert((xr(c) & a) == 0);
        if (z)
            for (int u = c; u; u = (u - 1) & c)
                pay(m | u, sign(u) * z);
    }
    return true;
}
// Only charged entries need to be evaluated on zero or one terminal.
// Tabulate the two halves separately. All full products here use 128 bits.
struct Simple {
    vector<Z> lo[partitions], hi[partitions];
    int half, npart, mask;
    void init(int a) {
        int j = 0;
        half = n / 2;
        mask = (1 << half) - 1;
        for (auto &u : parts[(states - 1) ^ a]) {
            assert(j < partitions);
            Factor f(a, u);
            f.table(lo[j], mask, Z(u.fac));
            f.table(hi[j], R ^ mask, Z(1));
            j++;
        }
        npart = j;
    }
    Wide at(int b) {
        int x = (R ^ b) & mask, y = (R ^ b) >> half;
        Wide z = 0;
        for (int j = 0; j < npart; j++)
            z += Wide(lo[j][x]) * hi[j][y];
        return z;
    }
} simple;
vector<Wide> ww;
bool singleton(int a) {
    simple.init(a);
    int iso = I[a], o = O[a];
    for (int j = 0; j < (int)pending[a].size(); j++) {
        int h = pending[a][j];
        entry[h] += added[a][j];
        pay(h & iso, added[a][j]);
    }
    for (int h : pending[a]) {
        if (entry[h] > 0 && simple.at(h) < entry[h]) {
            fail = a;
            return false;
        }
        entry[h] = 0;
    }
    for (auto &u : parts[(states - 1) ^ a]) {
        Factor f(a, u);
        f.table(ww, iso, f.all(o, Wide(u.fac)));
        for (int j = 0; j < (int)ww.size(); j++)
            pay(put(j, iso), -ww[(ww.size() - 1) ^ j]);
    }
    return true;
}
bool solve() {
    R = (1 << n) - 1;
    entry.assign(R + 1, 0);
    rightcost.assign(R + 1, 0);
    rightidx.clear();
    for (int a = 0; a < states; a++) {
        I[a] = O[a] = 0;
        for (int j = 0; j < n; j++) {
            if (!(D[j] & a))
                I[a] |= 1 << j;
            if (sign(D[j] & a) < 0)
                O[a] |= 1 << j;
        }
        E[a] = R ^ I[a] ^ O[a];
        if (pc(a) >= 2)
            nodes[a].init(a);
        else {
            pending[a].clear();
            added[a].clear();
        }
    }
    for (int a = states - 1; a >= 1; a--)
        if (pc(a) > 1 && !layer(a))
            return false;
    for (int a = 1; a < states; a *= 2)
        if (!singleton(a))
            return false;
    simple.init(0);
    assert(simple.at(0) + rightcost[0] == 0);
    for (int j : rightidx)
        if (rightcost[j] < 0 && simple.at(j) + rightcost[j] < 0) {
            // A negative coefficient in the product basis can be harmless.
            // Evaluate all right-only eigenvalues by the subset zeta transform.
            diag++;
            for (int b = 0; b <= R; b++)
                rightcost[b] = (rightcost[b] + simple.at(b)) * (1 << pc(b));
            for (int i = 1; i <= R; i *= 2)
                for (int b = 0; b < R; b += 2 * i)
                    for (int z = b; z < b + i; z++)
                        rightcost[z + i] += rightcost[z];
            if (*min_element(rightcost.begin(), rightcost.end()) < 0) {
                fail = 0;
                return false;
            }
            return true;
        }
    return true;
}
#ifdef FLOW_SIX
// Six terminals, at most sixteen right sites. Report one result per
// graph so the caller can pass any failures to the direct checker.
int main() {
    init();
    int count = 0;
    while (cin >> n) {
        assert(n > 0 && n <= 16);
        for (int i = 0; i < n; i++) {
            cin >> D[i];
            assert(cin && D[i] > 0 && D[i] < states);
        }
        cout << solve() << '\n';
        count++;
    }
    assert(cin.eof() && count);
}
#elif !defined(FLOW_AUDIT)
// Take the first element in each S5 orbit, then filter by terminal degree.
int types[26], pos[32];
void representatives() {
    int maps[120][26], degree[5] = {};
    int perm[5] = {0, 1, 2, 3, 4}, num = 0;
    for (int i = 0; i < 26; i++)
        for (int j = 0; j < 5; j++)
            if (types[i] >> j & 1)
                degree[j] |= 1 << i;
    do {
        for (int i = 0; i < 26; i++) {
            int t = 0;
            for (int j = 0; j < 5; j++)
                if (types[i] >> j & 1)
                    t |= 1 << perm[j];
            maps[num][i] = 1 << pos[t];
        }
        num++;
    } while (next_permutation(perm, perm + 5));
    assert(num == 120);
    vector<bool> seen(1 << 26);
    int total = 0;
    for (int s = 0; s < (1 << 26); s++) {
        if (seen[s])
            continue;
        bool keep = true;
        for (int d : degree)
            if (pc(s & d) < 2)
                keep = false;
        for (auto &action : maps) {
            int t = 0;
            for (int i = s; i; i &= i - 1)
                t |= action[__builtin_ctz(i)];
            assert(t >= s);
            if (!seen[t]) {
                seen[t] = true;
                total++;
            }
        }
        if (keep)
            cout << s << '\n';
    }
    assert(total == (1 << 26));
}
int main(int argc, char **argv) {
    int k = 0;
    for (int t = 0; t <= 31; t++)
        if (pc(t) >= 2) {
            pos[t] = k;
            types[k++] = t;
        }
    assert(k == 26);
    if (argc == 2 && string(argv[1]) == "--list") {
        representatives();
        return 0;
    }
    assert(argc == 1);
    init();
    int total = 0, changed = 0, unsolved = 0, mask;
    while (cin >> mask) {
        assert(mask > 0 && mask < (1 << 26));
        n = 0;
        for (int i = 0; i < 26; i++)
            if (mask >> i & 1)
                D[n++] = types[i];
        assert(n <= 26);
        int tries = 0;
        while (!solve()) {
            if (++tries == 10) {
                cout << "unresolved " << mask << " " << fail << endl;
                unsolved++;
                break;
            }
            // Relabel the terminals, preserving the incidence graph.
            for (int i = 0; i < n; i++)
                D[i] = ((D[i] << 1) & 31) | (D[i] >> 4);
            sort(D, D + n);
            if (tries >= 5)
                reverse(D, D + n);
        }
        changed += tries != 0;
        total++;
    }
    assert(cin.eof() && total > 0);
    cout << total << " graphs " << changed << " reordered " << diag << " diagonal tests "
         << unsolved << " unresolved" << endl;
    return unsolved != 0;
}
#endif
