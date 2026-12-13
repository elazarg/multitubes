// Finite coefficient test for right sites of degree two, up to five terminals.
// See squarefree-pairs.md for the recurrence and the omitted slices.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
#define SUB(i, x) for (int i = x; i >= 0; i = i ? ((i - 1) & (x)) : -1)
using Z = int64_t;
int wt(int s) { return __builtin_popcount(s); }
int sign(int s) { return s % 2 ? -1 : 1; }
struct Partition {
    vector<int> blocks;
    int factor;
};
vector<Partition> parts[32];
int edge[10], joined[1024], parity[1024], inside[32], cut[32], power3[12] = {1}, all, N, L;
int cycle[1024], component[1024];

// Increasing edge masks fix the order for all induced subgraphs.
void init(int n) {
    for (auto &p : parts)
        p.clear();
    N = n * (n - 1) / 2;
    L = (1 << n) - 1;
    all = (1 << N) - 1;
    int k = 0;
    for (int i = 1; i <= L; i++)
        if (wt(i) == 2)
            edge[k++] = i;
    for (int i = 1; i <= N; i++)
        power3[i] = 3 * power3[i - 1];
    parts[0].push_back({{}, 1});
    for (int i = 1; i <= L; i++) {
        int b = i & -i;
        for (auto p : parts[i ^ b]) {
            for (auto &v : p.blocks) {
                v ^= b;
                parts[i].push_back(p);
                v ^= b;
            }
            p.blocks.push_back(b);
            p.factor *= -int(p.blocks.size());
            parts[i].push_back(p);
        }
        for (int j = 0; j < N; j++) {
            if ((i & edge[j]) == edge[j])
                inside[i] |= 1 << j;
            if (wt(i & edge[j]) == 1)
                cut[i] |= 1 << j;
        }
    }
    for (int i = 1; i <= all; i++) {
        int j = i & (i - 1), b = edge[__builtin_ctz(i)];
        joined[i] = joined[j] | b;
        parity[i] = parity[j] ^ b;
        int f = b;
        while (1) {
            int a = f | joined[cut[f] & i];
            if (a == f)
                break;
            f = a;
        }
        component[i] = inside[f] & i;
        // A nonempty Eulerian simple graph with as many vertices as edges
        // on at most five vertices is a single cycle. Prefer 4, then 5, then 3.
        auto score = [](int c) { return wt(c) == 4 ? 6 : wt(c); };
        SUB(c, i) if (c && !parity[c] && wt(joined[c]) == wt(c)) {
            if (score(c) >= score(cycle[i]))
                cycle[i] = c;
        }
    }
}
// Normalized triangular inverse for the two-edge paths after stripping leaves.
// m marks terminals, h marks edge classes. t is the set of occupied classes,
// o the ones occupied an odd number of times.
int inv(int m, int h, int t, int o) {
    if (!t)
        return 1;
    int a = joined[t];
    m &= a;
    if ((!h && !m) || (m == a && h == t))
        return 1;
    if (component[t] != t) {
        int d = component[t], r = t ^ d;
        return inv(m, h & d, d, o & d) * inv(m, h & r, r, o & r);
    }
    int s = sign(wt(a) + wt(o));

    int e = t ^ o, c = e ? (e & -e) : cycle[t];
    if (!c) {
        assert(s < 0);
        return 0;
    }
    if (!(h & c))
        return inv(m, h, t ^ c, o & ~c);
    return (!m && !(h & ~c)) ? s : 0;
}
Z rows = 0, fixes = 0;
int m, h, o, axes, ix[10], len;
Z tab[59049], w[59049], total[59049];
// Ternary digits of extra counts are absent, odd, positive even.
void filltab(int a, int t, int odd, int r, int k, int code) {
    if (!r) {
        if (parity[odd ^ o] & m)
            return;
        tab[code] = inv(m, h & inside[a], t, odd);
        return;
    }
    int i = __builtin_ctz(r), b = 1 << i;
    r ^= b;
    filltab(a, t, odd, r, k + 1, code);
    if ((inside[a] & b) && (!(h & b) || !(edge[i] & m))) {
        filltab(a, t | b, odd ^ b, r, k + 1, code + power3[k]);
        filltab(a, t | b, odd, r, k + 1, code + 2 * power3[k]);
    }
}
using Key = tuple<int, int, int>;
map<Key, vector<Z>> cache;
void run() {
    int f = L ^ m;
    axes = all ^ (h & inside[m]);
    len = power3[wt(axes)];
    int j = 0;
    for (int r = axes; r; r &= r - 1)
        ix[j++] = __builtin_ctz(r);
    fill(total, total + len, 0);
    SUB(u, f) {
        if (cut[u] & h)
            continue;
        int a = m | u;
        // With m empty and U fixed, marks outside U are isolates.
        const bool save = !m && wt(a) <= 3;
        Key key = {a, h & inside[a], o & inside[a]};
        if (save && cache.count(key)) {
            auto &saved = cache.at(key);
            for (int i = 0; i < len; i++)
                total[i] += saved[i];
            continue;
        }
        fill(tab, tab + len, 0);
        filltab(a, h & inside[a], o & inside[a], axes, 0, 0);
        if (none_of(tab, tab + len, [](Z v) { return v; }))
            continue;
        vector<Z> saved;
        if (save)
            saved.resize(len);
        for (auto &p : parts[f ^ u]) {
            copy(tab, tab + len, w);
            for (int i = 0; i < j; i++) {
                int b = 1 << ix[i], v = (cut[u] & b) ? 1 : -1, d = 1;
                for (int q : p.blocks)
                    d += 2 * !!(cut[q] & b);
                if (!(inside[a] & b)) {
                    if (cut[a] & b) {
                        if (!(edge[ix[i]] & m))
                            d += v;
                    } else
                        d += v;
                    v = 0;
                }
                assert(d >= 0 && d <= (v ? 3 : 4));
                int stride = power3[i];
                for (int start = 0; start < len; start += 3 * stride)
                    for (int k = start; k < start + stride; k++) {
                        Z x = w[k], y = w[k + stride], z = w[k + 2 * stride];
                        w[k] = 2 * x;
                        w[k + stride] = 2 * (d * x + v * y);
                        w[k + 2 * stride] = d * (d - 1) * x + v * (2 * d - 1) * y + z;
                    }
            }
            int mult = sign(wt(f)) * p.factor;
            Z *dest = save ? saved.data() : total;
            for (int i = 0; i < len; i++)
                dest[i] += mult * w[i];
        }
        if (save) {
            for (int i = 0; i < len; i++)
                total[i] += saved[i];
            cache.emplace(key, move(saved));
        }
    }
    rows += len;
}
// Terminal sign reversals use a parent obtained by removing an isolated
// terminal. Both rows have exactly the same suppressed edge axes.
void repair() {
    int a = joined[h], f = L ^ a;
    vector<Z> vals[32];
    SUB(x, f) {
        m = x | a;
        if (!m)
            continue;
        run();
        vals[m].assign(total, total + len);
    }
    for (int k = 0; k < len; k++) {
        SUB(x, f) {
            m = a | x;
            if (!m || vals[m][k] >= 0)
                continue;
            int p = 0;
            for (int i = x; i; i &= i - 1) {
                int t = m ^ (i & -i);
                if (t && (!p || vals[t][k] > vals[p][k]))
                    p = t;
            }
            assert(p && vals[p][k] >= -2 * vals[m][k]);
            vals[p][k] += 2 * vals[m][k];
            vals[m][k] = 0;
            fixes++;
        }
    }
}
// Pay for the deletion of one distinguished mark of an odd class.
// A fixed parent can be reached only with one unmarked site on that axis.
// The degree-one function majorizes its indicator at all multiplicities.
map<Key, Z> payments;
int right_fixes = 0;
void check_right() {
    for (int k = 0; k < len; k++) {
        if (total[k] >= 0)
            continue;
        assert(L == 31 && h == o && wt(h) == 3 && !parity[h]);
        int b = h & -h, stride = power3[__builtin_ctz(b)];
        assert((k / stride) % 3 == 0 && total[k] >= -2048);
        for (int parent : {h, h ^ b}) {
            payments[{parent, h ^ b, k + stride}] -= 2 * total[k];
        }
        right_fixes++;
    }
}
void verify(int n) {
    init(n);
    rows = fixes = 0;
    cache.clear();
    // At most 1082 in absolute partition weights, row sums <= 12.
    Z mass = 0;
    SUB(u, L) for (auto &p : parts[u]) mass += abs(p.factor);
    assert(mass <= 1082 && 2 * mass * 61917364224LL < INT64_MAX); // 12^10
    SUB(t, all) {
        h = t;
        SUB(x, h) {
            o = x;
            bool grouped = n == 5 && h == o && wt(h) <= 3 && joined[h] != L;
            if (grouped)
                repair();
            for (m = 0; m <= L; m++) {
                if ((cut[m] & h) || (!m && !h))
                    continue;
                if (grouped && m && !(joined[h] & ~m))
                    continue;
                // If a free marked component cannot fit on a cycle, the numerator
                // omits a terminal. Its row follows from the smaller projection.
                bool forced = false;
                for (int i = L ^ m; i; i &= i - 1)
                    if (wt(cut[i & -i] & h) > 2)
                        forced = true;
                if (forced)
                    continue;
                run();
                if (!m)
                    check_right();
                else
                    assert(*min_element(total, total + len) >= 0);
            }
        }
    }
    Z checked = rows;
    int previous = -1;
    m = 0;
    for (auto [key, cost] : payments) {
        auto [marked, odd, index] = key;
        assert(cost > 0);
        if (marked != previous || o != odd) {
            h = previous = marked;
            o = odd;
            run();
        }
        assert(total[index] >= cost);
    }
    cout << n << " terminals, " << checked << " coefficients, " << fixes << " terminal and "
         << right_fixes << " right sign reversals" << endl;
}
int main() {
    for (int n = 2; n <= 5; n++)
        verify(n);
}
