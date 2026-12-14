// Reconstruct full signed columns for sample graphs from squarefree_flow.cpp.
// Compute Q independently from the reciprocal convolution, with no partition formula.
#define FLOW_AUDIT
#include "squarefree_flow.cpp"

namespace {
vector<int> H, odd;
vector<Z> residual;
int64_t columns = 0, coefficients = 0;

int mask(int a, int j) { return a | (j << 5); }

void target() {
    int full = mask(31, R);
    vector<int> adj(n + 5, 0);
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < n; j++)
            if (D[j] >> i & 1) {
                adj[i] |= 1 << (j + 5);
                adj[j + 5] |= 1 << i;
            }
    H.assign(full + 1, 1);
    odd.assign(full + 1, 0);
    residual.assign(full + 1, 0);
    residual[full] = 1;
    for (int s = 1; s <= full; s++) {
        int bit = s & -s, t = s ^ bit;
        odd[s] = odd[t] ^ adj[__builtin_ctz(bit)];
        H[s] = (odd[t] & bit) ? H[t] : -H[t];
        Z b = 0;
        for (int j = s; j; j = (j - 1) & s)
            b -= H[j] * residual[full ^ (s ^ j)];
        residual[full ^ s] = b;
    }
    coefficients += full + 1;
}

// Subtract q P_m (I + i K_x)(I + j K_y), omitting absent factors.
// Check the actual local Pauli commutators on the generators.
void emit(Z q, int m, int x, int i, int y = 0, int j = 0) {
    if (!q)
        return;
    assert(q > 0 && x && abs(i) == 1 && ((y && abs(j) == 1) || (!y && !j)));
    assert((odd[x] & y) == (odd[y] & x));
    assert(!((odd[x] | odd[y]) & mask(0, m)));
    columns++;
    SUB(b, m) {
        int u = mask(0, b);
        residual[u] -= q;
        residual[x ^ u] -= i * q;
        if (y) {
            residual[y ^ u] -= j * q;
            residual[x ^ y ^ u] -= i * j * q;
        }
    }
}

vector<Z> readrow(int a) {
    vector<Z> row(R + 1);
    for (int j = 0; j <= R; j++)
        row[j] = residual[mask(a, j)];
    for (int u = I[a]; u; u &= u - 1) {
        int b = u & -u;
        SUB(j, R ^ b) row[j] -= row[j | b];
    }
    return row;
}

void replay() {
    target();
    for (int a = 31; a > 0; a--) {
        auto row = readrow(a);
        if (pc(a) == 1) {
            for (int j = 0; j <= R; j++) {
                int x = mask(a, j & ~I[a]);
                assert(row[j] >= 0);
                emit(row[j], j & I[a], x, 1);
            }
        } else {
            auto &nd = nodes[a];
            vector<Z> remain = nd.cycle;
            SUB(m, I[a]) SUB(o, O[a]) for (int key : nd.keys) {
                int base = nd.base[key] | o;
                auto move = [&](Z q, int from, int to) {
                    if (from == to || !q)
                        return;
                    int c = from ^ to;
                    int x = mask(a, from), y = mask(0, c);
                    emit(abs(q), m, x, (q > 0 ? 1 : -1) * H[x], y, -H[y]);
                    remain[take(m | c, I[a] | E[a])] -= abs(q);
                };
                Z d = 0;
                for (int t : nd.bucket[key]) {
                    Z q = H[mask(a, t | o)] * row[m | o | t];
                    move(q, t | o, base);
                    d += q;
                }
                assert(d == nd.val[(nd.num[key] << nd.shift) | take(o | m, R ^ E[a])]);
                if (d > 0) {
                    Cut cut = findcut(a, o, nd.bucket[key]);
                    assert(cut.t >= 0);
                    move(d, base, cut.t);
                    int x = mask(cut.x, cut.c), y = x ^ mask(a, cut.t);
                    emit(d, m, x, -H[x], y, -H[y]);
                } else {
                    int x = mask(a, base);
                    emit(-d, m, x, -H[x]);
                }
            }
            // Return any excess cycle payments as right-only product terms.
            for (int i = 0; i < (int)remain.size(); i++)
                if (remain[i]) {
                    int b = put(i, I[a] | E[a]), x = mask(0, b & E[a]);
                    emit(remain[i], b & I[a], x, -H[x]);
                }
        }
        for (int j = 0; j <= R; j++)
            assert(residual[mask(a, j)] == 0);
    }
    if (!diag) {
        auto row = readrow(0);
        for (int j = 0; j <= R; j++) {
            assert(row[j] >= 0);
            assert(row[j] == simple.at(j) + rightcost[j]);
        }
    }
    // Direct Walsh transform on the surviving right-only coefficients.
    for (int i = 1; i <= R; i *= 2)
        SUB(b, R ^ i) {
            Z &x = residual[mask(0, b)], &y = residual[mask(0, b | i)];
            Z t = x;
            x += y;
            y = t - y;
        }
    for (int j = 0; j <= R; j++) {
        assert(residual[mask(0, j)] >= 0);
        if (diag)
            assert(residual[mask(0, j)] == rightcost[R ^ j]);
    }
}
} // namespace

int main() {
    init();
    int s, count = 0, diagonal = 0;
    while (cin >> s) {
        n = 0;
        int i = 0;
        for (int x = 1; x < 32; x++)
            if (pc(x) >= 2) {
                if (s >> i & 1)
                    D[n++] = x;
                i++;
            }
        assert(n > 0 && n <= 15);
        diag = 0;
        assert(solve());
        replay();
        diagonal += diag;
        count++;
    }
    assert(cin.eof() && count);
    cout << count << " graphs, " << columns << " columns, " << coefficients << " coefficients, "
         << diagonal << " diagonal tests" << endl;
}
