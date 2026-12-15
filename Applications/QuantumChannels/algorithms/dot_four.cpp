// Orbit tables for subgraphs of the binary dot product graph on 15+15 vertices.
// With DOUBLE_TRIPLES check the 14+14 graph with two copies of every binary triple.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
// Build with signed overflow traps, including on the 128-bit coefficients.
using Z = __int128_t;
#ifdef DOUBLE_TRIPLES
constexpr int K = 1 << 14, M = K - 1, Full = M | (M << 15);
#else
constexpr int K = 1 << 15, M = K - 1, Full = (1 << 30) - 1;
#endif
int bit(int x) {
    return __builtin_ctz(x);
}
int pc(int x) {
    return __builtin_popcount(x);
}
int sign(int x) {
    return __builtin_parity(x) ? -1 : 1;
}
string show(Z x) {
    return x < 0 ? "-" + show(-x) : (x < 10 ? "" : show(x / 10)) + to_string(int(x % 10));
}
#define EACH(a, s) for (int a = (s); a; a = (a - 1) & (s))
#define BITS(a, s) for (int a = (s); a; a &= a - 1)

// In the default mode bit i-1 represents the nonzero binary vector i on one side.
// Tabulate the action on two chunks of each mask.
struct Side {
    int v[16] = {}, lo[256] = {}, hi[128] = {};
    void init() {
        for (int x = 1; x < 256; x++)
            lo[x] = lo[x & (x - 1)] | 1 << (v[bit(x) + 1] - 1);
        for (int x = 1; x < 128; x++)
            hi[x] = hi[x & (x - 1)] | 1 << (v[bit(x) + 9] - 1);
    }
    int operator()(int x) const { return lo[x & 255] | hi[x >> 8]; }
};
struct Map {
    Side a, b;
    int operator()(int x) const { return a(x & M) | (b(x >> 15) << 15); }
};
vector<Map> G;
int backward[20160];
int label[K], nbr[16];
// Symmetric difference of open neighbourhoods, and sign in Z.
int odd(int x) {
    return nbr[label[x >> 15]] | (nbr[label[x & M]] << 15);
}
int h(int s) {
    return sign(s) * sign((s >> 15) & nbr[label[s & M]]);
}
#ifdef DOUBLE_TRIPLES
// Binary triples in bits 0..6, their second copies in bits 7..13.
// Use the low copy at every singleton of a canonical mask.
int canonical(int s) {
    int high = s >> 7;
    return (s & 127) | high | (((s & 127) & high) << 7);
}
// Each singleton in a retained pair of twins has two labelled realizations.
int ways(int x, int pool) {
    return 1 << pc((x ^ (x >> 7)) & pool & (pool >> 7));
}
void init() {
    for (int s = 1; s < K; s++)
        label[s] = label[s & (s - 1)] ^ (bit(s) % 7 + 1);
    for (int i = 1; i <= 7; i++)
        for (int j = 0; j < 14; j++)
            if (sign(i & (j % 7 + 1)) == -1)
                nbr[i] |= 1 << j;
    for (int m = 0; m < 512; m++) {
        Map g;
        int mask = 0;
        for (int j = 1; j <= 7; j++) {
            int y = g.a.v[j & (j - 1)] ^ ((m >> (3 * bit(j))) & 7);
            g.a.v[j] = y;
            mask |= 1 << y;
        }
        if (mask != 254)
            continue;
        for (int j = 1; j <= 7; j++) {
            for (int k = 1; k <= 7; k++) {
                int x = 1;
                while (x <= 7 && sign(g.a.v[x] & k) == sign(x & j))
                    x++;
                if (x > 7)
                    g.b.v[j] = k;
            }
            assert(g.b.v[j]);
            g.a.v[j + 7] = g.a.v[j] + 7;
            g.b.v[j + 7] = g.b.v[j] + 7;
        }
        g.a.v[15] = g.b.v[15] = 15;
        g.a.init();
        g.b.init();
        G.push_back(g);
    }
    assert(G.size() == 168);
    for (int i = 0; i < 168; i++) {
        backward[i] = -1;
        for (int j = 0; j < 168; j++) {
            int x = 1;
            while (x <= 14 && G[j].a.v[G[i].a.v[x]] == x && G[j].b.v[G[i].b.v[x]] == x)
                x++;
            if (x == 15)
                backward[i] = j;
        }
        assert(backward[i] >= 0);
        for (int x = 0; x < 14; x++)
            assert(odd(G[i](1 << x)) == G[i](odd(1 << x)));
    }
}
#else
int canonical(int s) { return s; }
int ways(int, int) { return 1; }
void init() {
    for (int s = 1; s < K; s++)
        label[s] = label[s & (s - 1)] ^ (bit(s) + 1);
    for (int i = 1; i < 16; i++)
        for (int j = 1; j < 16; j++)
            if (sign(i & j) == -1)
                nbr[i] |= 1 << (j - 1);
    // Enumerate linear maps by images of the four unit vectors.
    // Solve for the contragredient by testing all dot products.
    for (int m = 0; m < 65536; m++) {
        Map g;
        int mask = 0;
        for (int j = 1; j < 16; j++) {
            int y = g.a.v[j & (j - 1)] ^ ((m >> (4 * bit(j))) & 15);
            g.a.v[j] = y;
            mask |= 1 << y;
        }
        if (mask != 65534)
            continue;
        for (int j = 1; j < 16; j++) {
            int k = 1;
            while (k < 16) {
                int x = 1;
                while (x < 16 && sign(g.a.v[x] & k) == sign(x & j))
                    x++;
                if (x == 16)
                    break;
                k++;
            }
            assert(k < 16);
            g.b.v[j] = k;
        }
        g.a.init();
        g.b.init();
        G.push_back(g);
    }
    assert(G.size() == 20160);
    for (int i = 0; i < int(G.size()); i++) {
        int code = 0;
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++)
                code |= ((G[i].b.v[1 << a] >> b) & 1) << (4 * b + a);
        static int table[65536];
        if (!i)
            for (int h = 0; h < int(G.size()); h++) {
                int m = 0;
                for (int p = 0; p < 4; p++)
                    m |= G[h].a.v[1 << p] << (4 * p);
                table[m] = h;
            }
        backward[i] = table[code];
        for (int x = 1; x < 16; x++) {
            assert(G[backward[i]].a.v[G[i].a.v[x]] == x);
            assert(G[backward[i]].b.v[G[i].b.v[x]] == x);
        }
    }
}

#endif

// Orbits of subsets of V under its setwise stabilizer.
// First reduce the left mask. For each representative l reduce the right
// mask by the subgroup fixing l. The product of orbit sizes gives count.
struct Row {
    int l = 0, mult = 0;
    vector<int> stab, rep, count;
    vector<int> id;
};
bool is_identity(const Map &g) {
    for (int i = 1; i < 16; ++i)
        if (g.a.v[i] != i || g.b.v[i] != i)
            return false;
    return true;
}
struct Catalog {
    int V, L, R;
    vector<int> group;
    vector<Row> rows;
    vector<int> to, index;
    vector<int> ls, rs, rank;
    Catalog(int s, bool direct = false)
        : V(s), L(s & M), R(s >> 15), to(L + 1, -1), index(L + 1, -1) {
        for (int j = 0; j < int(G.size()); j++)
            if (G[j](s) == s && (!direct || is_identity(G[j])))
                group.push_back(j);
        for (int x = L;; x = (x - 1) & L) {
            if (direct || canonical(x) == x)
                ls.push_back(x);
            if (!x)
                break;
        }
        reverse(ls.begin(), ls.end());
        for (int x = R;; x = (x - 1) & R) {
            if (direct || canonical(x) == x)
                rs.push_back(x);
            if (!x)
                break;
        }
        reverse(rs.begin(), rs.end());
        rank.resize(R + 1, -1);
        for (int i = 0; i < int(rs.size()); i++)
            rank[rs[i]] = i;
        for (int x : ls)
            if (to[x] < 0) {
                int ix = rows.size();
                rows.emplace_back();
                auto &row = rows.back();
                row.l = x;
                for (int j : group) {
                    int u = G[j].a(x);
                    if (to[u] < 0) {
                        row.mult++;
                        index[u] = ix;
                        to[u] = backward[j];
                        assert(to[u] >= 0 && G[to[u]].a(u) == x);
                    }
                    if (u == x)
                        row.stab.push_back(j);
                }
                assert(row.mult * row.stab.size() == group.size());
                row.id.resize(rs.size(), -1);
                for (int y : rs)
                    if (row.id[rank[y]] < 0) {
                        int cnt = 0;
                        for (int j : row.stab) {
                            int w = G[j].b(y);
                            if (row.id[rank[w]] < 0) {
                                row.id[rank[w]] = int(row.rep.size());
                                cnt++;
                            }
                            assert(row.id[rank[w]] == int(row.rep.size()));
                        }
                        row.rep.push_back(y);
                        int copies = direct ? 1 : ways(x, L) * ways(y, R);
                        row.count.push_back(cnt * row.mult * copies);
                    }
            }
#ifdef DOUBLE_TRIPLES
        if (!direct) {
            for (int a = L;; a = (a - 1) & L) {
                to[a] = to[canonical(a)];
                index[a] = index[canonical(a)];
                if (!a) break;
            }
            for (int b = R;; b = (b - 1) & R) {
                rank[b] = rank[canonical(b)];
                if (!b) break;
            }
        }
#endif
    }
};

// tbl[i][x] contains [z_l] 1/Z for left representative l at row i,
// multiplied by product (1+2z_y) over right neighbours of label x.
// In particular x=0 gives all reciprocal coefficients for this row.
struct Coeff {
    vector<array<vector<Z>, 16>> tbl;
    const Catalog &cat;
    Coeff(const Catalog &all) : cat(all) {
        tbl.resize(cat.rows.size());
        for (int i = 0; i < int(tbl.size()); i++) {
            const Row &row = cat.rows[i];
            int l = row.l;
            vector<Z> v(K);
            if (!l)
                fill(v.begin(), v.end(), 1);
            // Cancel the purely right factor of Z before removing a
            // nonempty left set s. Its neighbourhood parity is label[s].
            EACH(s, l) {
                int a = l ^ s, j = cat.to[a];
                assert(cat.index[a] < i);
                const auto &p = G[j];
                const auto &b = tbl[cat.index[a]][p.a.v[label[s]]];
                if (sign(s) < 0)
                    for (int y : row.rep)
                        v[y] += b[p.b(y)];
                else
                    for (int y : row.rep)
                        v[y] -= b[p.b(y)];
            }
            for (int y = 0; y < K; y++) {
                v[y] = v[row.rep[row.id[cat.rank[y]]]];
                assert(v[y] > 0);
            }
            for (int x = 0; x < 16; x++) {
                auto &t = tbl[i][x];
                t = v;
                BITS(w, nbr[x]) {
                    int d = w & -w;
                    for (int y = 0; y < K; y += 2 * d)
                        for (int q = y; q < y + d; q++)
                            t[q + d] += 2 * t[q];
                }
            }
        }
    }
    Z operator()(int s) const {
        int a = s & M;
        return tbl[cat.index[a]][0][G[cat.to[a]].b(s >> 15)];
    }
};

// A column is a list of signed stabilizer labels. Glue across components
// and articulation vertices. On a remaining block with positive sign,
// enumerate the binary Laplacian kernel and prefer a balanced split
// among splits with both signs positive, if available.
using Col = vector<pair<int, int>>;
int component(int s) {
    int a = s & -s, j = a;
    while (j) {
        int v = odd(j & -j) & s & ~a;
        j = (j & (j - 1)) | v;
        a |= v;
    }
    return a;
}
Col basis(int s, bool direct = false);
Col join(int l, int r, bool direct) {
    Col a = basis(l, direct), b = basis(r, direct), out;
    for (auto [x, u] : a)
        for (auto [y, v] : b)
            if (!((x ^ y) & l & r))
                out.emplace_back(x | y, u * v);
    return out;
}
Col basis(int s, bool direct) {
    if (!s)
        return {{0, 1}};
    int a = component(s);
    if (a != s)
        return join(a, s ^ a, direct);
    BITS(i, s) {
        int t = i & -i;
        int u = component(s ^ t);
        if (u != (s ^ t))
            return join(u | t, s ^ u, direct);
    }
    if (h(s) < 0)
        return {{0, 1}, {s, 1}};
    int piv[30] = {}, code[30], best = 0, score = -1;
    vector<int> span = {0};
    BITS(i, s) {
        int u = i & -i, y = (odd(u) & s) ^ (odd(s) & u);
        while (y && piv[bit(y)]) {
            u ^= code[bit(y)];
            y ^= piv[bit(y)];
        }
        if (y) {
            piv[bit(y)] = y;
            code[bit(y)] = u;
            continue;
        }
        int n = span.size();
        for (int j = 0; j < n; j++) {
            int v = u ^ span[j];
            span.push_back(v);
            if (v == s)
                continue;
            int q = min(pc(v), pc(s ^ v));
            int r = q + 40 * (h(v) > 0);
            if (direct ? v > best : r > score) {
                best = v;
                score = r;
            }
        }
    }
    assert(best);
    return {{0, 1}, {s, 1}, {best, -h(best)}, {s ^ best, -h(s ^ best)}};
}
// Check a signed column by generating its support from independent vectors.
void verify(int s, const Col &c) {
    vector<pair<int, int>> span = {{0, 1}};
    int piv[30] = {};
    for (auto [u, x] : c) {
        assert(!(u & ~s) && abs(x) == 1);
        int v = u;
        while (v && piv[bit(v)])
            v ^= piv[bit(v)];
        if (!v)
            continue;
        piv[bit(v)] = v;
        int n = span.size();
        for (int i = 0; i < n; i++) {
            auto [a, y] = span[i];
            assert((a & odd(u)) == (u & odd(a)));
            span.emplace_back(a ^ u, x * y);
        }
    }
    auto cp = c;
    sort(cp.begin(), cp.end());
    sort(span.begin(), span.end());
    assert(cp == span);
}

// Store checked columns transported by graph automorphisms. Every label
// is contained in the top set, so restricting to an induced graph that
// contains this set preserves local commutation and the signed subgroup.
struct Library {
    const Catalog &cat;
    vector<Col> cols;
    Library(const Catalog &all) : cat(all), cols(cat.rows.size() * K) {
        for (int i = 0; i < int(cat.rows.size()); i++) {
            const auto &row = cat.rows[i];
            for (int y : row.rep) {
                int s = row.l | (y << 15);
                auto c = basis(s);
                verify(s, c);
                for (int j : row.stab) {
                    auto &out = cols[i * K + G[j].b(y)];
                    if (out.empty()) {
                        out.reserve(c.size());
                        for (auto [v, x] : c)
                            out.emplace_back(G[j](v), x);
                    }
                }
            }
        }
    }
    template <class Func> void apply(int t, Func f) const {
        int a = t & M;
        int j = cat.to[a];
        const auto &g = G[backward[j]];
        const auto &c = cols[cat.index[a] * K + G[j].b(t >> 15)];
        assert(!c.empty());
        for (auto [u, x] : c)
            f(g(u), x);
    }
};

// Work in orbit totals. Each unit column represents a uniform average
// over the automorphisms fixing V setwise. Labels in one orbit add.
struct Solver {
    Catalog cat;
    vector<int> offset, rep;
    vector<Z> res;
    int id(int s) {
        int u = s & M;
        int j = cat.index[u];
        return offset[j] + cat.rows[j].id[cat.rank[G[cat.to[u]].b(s >> 15)]];
    }
    // For exceptional small cases use every label, with the last
    // admissible mask as the split. Check these columns before use.
    bool direct;
    template <class Func> void apply(int t, Func f) const {
        if (!direct) {
            lib.apply(t, f);
            return;
        }
        auto c = basis(t, true);
        verify(t, c);
        for (auto [u, x] : c)
            f(u, x);
    }
    map<int, Col> inv;
    vector<pair<Z, Col>> extra;
    // Express one coordinate vector in the triangular column basis.
    const Col &inverse(int i) {
        if (inv[i].empty()) {
            map<int, int> v;
            v[i] = 1;
            apply(rep[i], [&](int u, int x) {
                if (u != rep[i])
                    for (auto [j, y] : inverse(id(u)))
                        v[j] -= x * y;
            });
            for (auto [j, y] : v)
                if (y)
                    inv[i].emplace_back(j, y);
        }
        return inv[i];
    }
    // Subtract a positive multiple of c without creating a new deficit.
    bool spend(Col c, int i) {
        map<int, int> cost;
        for (auto [t, x] : c)
            for (auto [j, y] : inverse(id(t)))
                cost[j] += x * y;
        if (cost[i] >= 0)
            return false;
        Z k = 1 + (-res[i] - 1) / (-cost[i]);
        for (auto [j, y] : cost)
            if (y > 0) {
                if (res[j] < y)
                    return false;
                k = min(k, res[j] / y);
            }
        for (auto [j, y] : cost)
            res[j] -= k * y;
        extra.emplace_back(k, c);
        return true;
    }
    // Try two locally commuting generators, then characters of the
    // whole space of even cuts on compatible supersets.
    bool repair(int i) {
        int s = rep[i], piv[30] = {}, code[30];
        if (direct) {
            EACH(u, cat.V) if (u != s && (s & odd(u)) == (u & odd(s))) {
                for (int z : {1, -1}) {
                    if (h(s) == -1 && z == h(u))
                        continue;
                    if (spend({{0, 1}, {s, -1}, {u, z}, {s ^ u, -z}}, i) && res[i] >= 0)
                        return true;
                }
            }
        } else {
            vector<int> vs = {0};
            for (int sub : {s, cat.V ^ s}) {
                BITS(a, sub) {
                    int u = a & -a, y = (odd(u) & s) ^ (odd(s) & u);
                    while (y && piv[bit(y)]) {
                        u ^= code[bit(y)];
                        y ^= piv[bit(y)];
                    }
                    if (y) {
                        piv[bit(y)] = y;
                        code[bit(y)] = u;
                    } else {
                        int n = vs.size();
                        for (int j = 0; j < n; j++)
                            vs.push_back(vs[j] ^ u);
                        if (vs.size() >= 1024)
                            break;
                    }
                }
                sort(vs.begin(), vs.end(),
                     [&](int u, int v) { return max(pc(u), pc(u ^ s)) < max(pc(v), pc(v ^ s)); });
                for (int u : vs)
                    if (u && u < (u ^ s)) {
                        assert((s & odd(u)) == (u & odd(s)));
                        for (int z : {-h(u), h(u)})
                            if (h(s) == 1 || z != h(u)) {
                                if (spend({{0, 1}, {s, -1}, {u, z}, {s ^ u, -z}}, i) && res[i] >= 0)
                                    return true;
                            }
                    }
            }
        }
        if (!extended)
            return false;
        int f = cat.V ^ s, part = 0;
        do {
            if (!((odd(s) & part) | (odd(part) & s))) {
                int w = s | part;
                vector<int> span = {0};
                int p[30] = {}, c[30];
                BITS(a, w) {
                    int u = a & -a, y = (odd(u) & w) ^ (odd(w) & u);
                    while (y && p[bit(y)]) {
                        u ^= c[bit(y)];
                        y ^= p[bit(y)];
                    }
                    if (y) {
                        p[bit(y)] = y;
                        c[bit(y)] = u;
                        continue;
                    }
                    int n = span.size();
                    for (int j = 0; j < n; j++)
                        span.push_back(span[j] ^ u);
                }
                int n = span.size();
                if (n >= 8 && n <= 1024)
                    for (int q = 1; q < n; q++) {
                        Col col;
                        for (int j = 0; j < n; j++)
                            col.emplace_back(span[j], sign(j & q));
                        if (spend(col, i) && res[i] >= 0)
                            return true;
                    }
            }
            part = (part - f) & f;
        } while (part);

        return false;
    }
    const Library &lib;
    bool extended;
    long long size = 0, repairs = 0;
    bool ok = false;
    Solver(int s, const Coeff &b, const Library &library, bool extend, bool plain)
        : cat(s, plain), direct(plain), lib(library), extended(extend) {
        long long mass = 0;
        for (auto &row : cat.rows) {
            size += row.rep.size();
            for (int count : row.count)
                mass += count;
        }
        assert(mass == (1LL << pc(s)));
        rep.reserve(size);
        res.reserve(size);
        for (auto &row : cat.rows) {
            offset.push_back(rep.size());
            for (int i = 0; i < int(row.rep.size()); i++) {
                int t = row.l | (row.rep[i] << 15);
                rep.push_back(t);
                res.push_back(row.count[i] * b(s ^ t));
            }
        }
        // With left-first lexicographic order every proper sublabel
        // has a strictly smaller orbit index. Eliminate from the top.
        vector<int> need;
        for (int i = int(size) - 1; i > 0; i--) {
            int t = rep[i];
            if (res[i] < 0)
                need.push_back(i);
            if (res[i])
                apply(t, [&](int u, int x) {
                    if (u != t) {
                        int j = id(u);
                        assert(j < i);
                        res[j] -= res[i] * x;
                    }
                });
        }
        assert(!res[0]);
        if (direct)
            stable_sort(need.begin(), need.end(), [&](int a, int b) {
                return pc(rep[a]) != pc(rep[b]) ? pc(rep[a]) > pc(rep[b]) : rep[a] < rep[b];
            });
        for (int i : need)
            if (res[i] < 0 && !repair(i))
                return;
        repairs = extra.size();
        // Replay in ascending order, consuming each multiplicity once.
        for (int i = 0; i < size; i++) {
            Z q = res[i];
            assert(q >= 0);
            if (!q)
                continue;
            int t = rep[i];
            res[i] = 0;
            apply(t, [&](int u, int x) { res[id(u)] += q * x; });
        }
        for (auto &[q, c] : extra) {
            verify(s, c);
            assert(q > 0);
            for (auto [u, x] : c)
                res[id(u)] += q * x;
        }
        // Compare the replayed expansion against the defining coefficients.
        int j = 0;
        for (auto &row : cat.rows)
            for (int n : row.count) {
                assert(id(rep[j]) == j && res[j] == n * b(s ^ rep[j]));
                j++;
            }
        ok = true;
    }
};
int swap_sides(int s) {
    return (s >> 15) | ((s & M) << 15);
}

// Independent orbit count from the cycle decomposition of each symmetry.
long long burnside(const Row &row, int y) {
    int s = row.l | (y << 15);
    long long st = 0, x = 0;
    for (int j : row.stab)
        if (G[j].b(y) == y) {
            st++;
#ifdef DOUBLE_TRIPLES
            // A fixed selection has constant selected count on each cycle of labels.
            long long fixed = 1;
            int u = s & (127 | (127 << 15));
            while (u) {
                int a = u & -u;
                fixed *= (s & (a << 7)) ? 3 : 2;
                while (u & a) {
                    u ^= a;
                    a = G[j](a);
                }
            }
            x += fixed;
#else
            int c = 0, u = s;
            while (u) {
                c++;
                int a = u & -u;
                while (u & a) {
                    u ^= a;
                    a = G[j](a);
                }
            }
            x += 1LL << c;
#endif
        }
    assert(st > 0 && x % st == 0);
    return x / st;
}

int main(int argc, char **argv) {
    init();
    Catalog cat(Full);
    Coeff b(cat);
    for (auto &row : cat.rows)
        for (int y : row.rep) {
            int s = row.l | (y << 15);
            assert(b(s) == b(swap_sides(s)));
            if (pc(s) <= 11) {
                Z x = b(s);
                EACH(t, s) x += h(t) * b(s ^ t);
                assert(x == !s);
            }
        }
    cerr << "b = " << show(b(Full)) << endl;
    Library lib(cat);
    cerr << "Library ready" << endl;
    // Default to the full check. A list of representative masks on
    // standard input allows workers to replay any subset independently.
    assert(argc == 1 ||
           (argc == 2 && (string(argv[1]) == "--list" || string(argv[1]) == "--subset")));
    bool list = argc == 2 && string(argv[1]) == "--list";
    set<int> subset;
    if (argc == 2 && !list) {
        int v;
        while (cin >> v)
            assert(subset.insert(v).second);
        assert(cin.eof() && !subset.empty());
    }
    vector<pair<int, long long>> work;
    long long mass[31] = {}, total = 0;
    for (auto &row : cat.rows)
        for (int k = 0; k < int(row.rep.size()); k++) {
            int y = row.rep[k], s = row.l | (y << 15);
            mass[pc(s)] += row.count[k];
#ifdef DOUBLE_TRIPLES
            if (!s)
                continue;
#else
            if (pc(s) < 14)
                continue;
#endif
            // Exchange the two colours and reduce once more.
            int i = cat.index[y];
            auto &r = cat.rows[i];
            int t = r.l | (r.rep[r.id[cat.rank[G[cat.to[y]].b(row.l)]]] << 15);
            bool ok = s <= t;
            BITS(i, s) if (pc(odd(i & -i) & s) < 2) ok = false;
            if (ok) {
                long long n = burnside(row, y);
                if (argc == 1 || list || subset.count(s))
                    work.emplace_back(s, n);
                total += n;
            }
        }
    long long choose = 1;
    for (int k = 0; k <= pc(Full); k++) {
        assert(mass[k] == choose);
        choose = choose * (pc(Full) - k) / (k + 1);
    }
#ifdef DOUBLE_TRIPLES
    assert(total == 226294168LL);
    assert(work.size() == (subset.empty() ? 11511 : subset.size()));
#else
    assert(total == 5090388777LL);
    assert(work.size() == (subset.empty() ? 22653 : subset.size()));
#endif
    if (list) {
        for (auto [s, n] : work)
            cout << s << " " << pc(s) << " " << n << '\n';
        return 0;
    }
    sort(work.begin(), work.end(), [](auto a, auto b) { return pc(a.first) > pc(b.first); });
    int failed = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : failed)
    for (int i = 0; i < int(work.size()); i++) {
        auto [s, n] = work[i];
        bool ok = false;
        long long repairs = 0;
        int trial = 0;
        // Two-generator repairs, then larger subspaces, then colour
        // exchange. On small graphs also try unaveraged columns.
        int trials = pc(s) <= 18 ? 4 : 3;
        for (; trial < trials; ++trial) {
            bool plain = trial == 3;
            int v = trial == 2 ? swap_sides(s) : s;
            Solver run(v, b, lib, trial > 0, plain);
            assert(run.size == (plain ? 1LL << pc(s) : n));
            if (run.ok) {
                ok = true;
                repairs = run.repairs;
                break;
            }
        }
        if (!ok)
            failed++;
#pragma omp critical
        cout << pc(s) << " " << s << " " << n << " " << repairs << " " << ok << " " << trial
             << endl;
    }
    cerr << work.size() << " cases, " << failed << " unresolved" << endl;
    return failed ? 1 : 0;
}
