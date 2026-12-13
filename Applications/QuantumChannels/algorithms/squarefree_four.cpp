// Finite test for arbitrary multiplicities on four terminals. See squarefree-four.md.
// Compile as C++17 with assertions enabled. All masks use the least significant bit first.
#ifdef NDEBUG
#error This proof needs assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <tuple>
#include <vector>
using namespace std;

using Integer = int64_t;
using Key = tuple<int, int, int>;
constexpr int SIZE = 1 << 16;
vector<int> bits[SIZE];
int joined[SIZE], parity[SIZE], leaves, even_degree;
int weight(int mask) { return __builtin_popcount(mask); }
int sign(int n) { return n % 2 ? -1 : 1; }
int trit_power[9] = {1};

// Descending, including the empty subset.
#define SUBSET(i, s) for (int i = (s); i >= 0; i = i ? ((i - 1) & (s)) : -1)

struct Partition {
    vector<int> blocks;
    int factor; // (-1)^(number of vertices + number of blocks) times factorial
};
vector<Partition> partitions[16];

void initialize() {
    for (int i = 1; i < SIZE; i++) {
        for (int j = 0; j < 16; j++)
            if (i >> j & 1)
                bits[i].push_back(j);
        int k = bits[i][0];
        joined[i] = k | joined[i & (i - 1)];
        parity[i] = k ^ parity[i & (i - 1)];
    }
    for (int i = 1; i <= 8; i++)
        trit_power[i] = 3 * trit_power[i - 1];
    partitions[0].push_back({{}, 1});
    for (int i = 1; i < 16; i++) {
        if (weight(i) % 2 == 0)
            even_degree |= 1 << i;
        if (weight(i) == 1)
            leaves |= 1 << i;
        int bit = i & -i;
        for (auto p : partitions[i ^ bit]) {
            for (int &block : p.blocks) {
                block |= bit;
                partitions[i].push_back({p.blocks, -p.factor});
                block ^= bit;
            }
            p.blocks.push_back(bit);
            p.factor *= int(p.blocks.size());
            partitions[i].push_back(p);
        }
    }
}

struct Side {
    int x, y;
};
bool feasible(int a, int t, int odd, Side side) {
    int left = 0;
    for (int r : bits[t]) {
        int crossing = r & (side.x ^ ((side.y >> r & 1) ? a : 0));
        if (weight(crossing) % 2)
            return false;
        if (odd >> r & 1)
            left ^= crossing;
    }
    return !left;
}

// a = active terminals, t = projected classes, odd = those of odd multiplicity.
Side choose(int a, int t, int odd) {
    int e = t & even_degree & ~odd, p = odd & even_degree;
    if (a == 15 && e && weight(p) == 1) {
        for (int x : bits[e]) {
            int y = p;
            for (int r : bits[t & ~even_degree])
                if (weight(r & x) % 2)
                    y |= 1 << r;
            if (feasible(a, t, odd, {x, y}))
                return {x, y};
        }
    }
    if (a == 15 && weight(t) == 3 && weight(p) == 2 && parity[p] != 15 && (e >> parity[p] & 1))
        return {parity[p], t};
    if (e)
        return {a, t ^ (e & -e)};
    if (a == 15 && weight(p) >= 4 && weight(p) <= 6) {
        int best = 0;
        SUBSET(b, p) {
            if (!parity[b] && weight(b) >= 3 && weight(b) <= 4 && weight(b) >= weight(best))
                best = b;
        }
        assert(best);
        return {a, t ^ best};
    }
    if ((weight(a) + weight(p)) % 2)
        return {0, 0}; // ordinary
    if (a != 15) {
        if (weight(p) == 3)
            return {a, t ^ p};
        assert(weight(p) == 1);
        return {bits[p][0], (odd >> a & 1) ? 0 : p};
    }
    for (int x = 14; x > 0; x--)
        SUBSET(y, t) {
            if (feasible(a, t, odd, {x, y}))
                return {x, y};
        }
    abort();
}

struct Part {
    int x, y, multiplier;
};
using Rule = vector<Part>;
map<Key, Rule> rules;

// Encode the two trivial sides and all proper sides by their character xi.
// Check the cut, the character law and the polar form on the entire space.
void validate(int a, int t, int odd, const Rule &sides) {
    int h = sign(weight(a) + weight(odd & even_degree));
    map<pair<int, int>, int> xi = {{{0, 0}, 1}, {{a, t}, h}};
    int sum = 1 + h;
    for (auto [x, y, c] : sides) {
        assert(!(x & ~a) && !(y & ~t) && abs(c) == 1 && feasible(a, t, odd, {x, y}));
        assert(xi.emplace(make_pair(x, y), -h * c).second);
        sum -= h * c;
    }
    assert(sum == 0);
    for (auto [u, f] : xi)
        for (auto [v, g] : xi) {
            auto [x, y] = u;
            auto [z, w] = v;
            assert(xi.at({x ^ z, y ^ w}) == f * g);
            assert((weight(x & z & parity[odd]) + weight(y & w & odd & ~even_degree)) % 2 == 0);
        }
}

Rule split(int a, int t, int odd, Side s) {
    int h = sign(weight(a) + weight(odd & even_degree));
    if (!s.x && !s.y)
        return {};
    return {{s.x, s.y, 1}, {a ^ s.x, t ^ s.y, h}};
}

const Rule &rule(int a, int t, int odd) {
    auto [it, added] = rules.try_emplace({a, t, odd});
    if (added) {
        it->second = split(a, t, odd, choose(a, t, odd));
        validate(a, t, odd, it->second);
    }
    return it->second;
}

void load_change(int types, const vector<int> &data) {
    assert(data.size() == 4 || data.size() == 8);
    int t = data[0], odd = data[1];
    assert(!(t & ~types) && !(odd & ~t) && joined[t] == 15);
    Rule sides;
    if (data.size() == 4)
        sides = split(15, t, odd, {data[2], data[3]});
    else {
        int h = sign(weight(odd & even_degree));
        int x = data[2], y = data[3], f = data[4], u = data[5], v = data[6], g = data[7];
        auto add = [&](int l, int r, int c) {
            sides.push_back({l, r, c});
            sides.push_back({15 ^ l, t ^ r, h * c});
        };
        add(x, y, f);
        add(u, v, g);
        add(x ^ u, y ^ v, -h * f * g);
    }
    validate(15, t, odd, sides);
    assert(rules.emplace(Key{15, t, odd}, sides).second);
}

struct Profile {
    int present = 0, odd = 0;
    void add(int r, int n) {
        if (!r)
            return;
        present |= 1 << r;
        odd ^= (n & 1) << r;
    }
    Profile restrict_to(int x, int y) const {
        Profile result;
        for (int r : bits[present & y])
            result.add(r & x, odd >> r & 1);
        return result;
    }
};

// Marked terminals m, marked right sites h and extra right sites j.
int inverse(int m, Profile h, Profile j) {
    int t = h.present | j.present, odd = h.odd ^ j.odd;
    int a = joined[t];
    m &= a;
    if ((!m && !h.present) || (m == a && !j.present))
        return 1;
    if (parity[j.odd] & m)
        return 0;
    for (int r : bits[h.present])
        if (weight(r & (a ^ m)) % 2)
            return 0;
    if (t & leaves) {
        for (int r : bits[t & leaves])
            if (((r & m) ? j.present : h.present) >> r & 1)
                return 0;
        return inverse(m, h.restrict_to(a, t & ~leaves), j.restrict_to(a, t & ~leaves));
    }
    // The only disconnected possibility after removing isolates and right leaves.
    if (weight(t) == 2 && !(bits[t][0] & bits[t][1])) {
        int value = 1;
        for (int r : bits[t])
            value *= inverse(m, h.restrict_to(r, 1 << r), j.restrict_to(r, 1 << r));
        return value;
    }
    int value = 0;
    for (auto [x, y, c] : rule(a, t, odd)) {
        if ((m & ~x) || (h.present & ~y))
            continue;
        value += c * inverse(m, h.restrict_to(x, y), j.restrict_to(x, y));
    }
    return value;
}

struct Test {
    int left, types, n;
    vector<Integer> table, work, total;
    Test(int l, int t) : left(l), types(t) {
        assert(weight(types) <= 8 && !(joined[types] & ~left));
        n = trit_power[weight(types)];
        table.resize(n);
        work.resize(n);
        total.resize(n);
        // Each nontrivial branch keeping all four terminals loses a class.
        // Large rules have at most three proper sides retaining any given mark.
        bool large = any_of(rules.begin(), rules.end(),
                            [](const auto &entry) { return entry.second.size() > 2; });
        // 150 bounds the sum of absolute partition weights. Reserve factors
        // two for a sign reversal and three for the doubled-class example.
        Integer limit =
            150 * (large ? trit_power[weight(types)] : 1) * (weight(types) <= 6 ? 3 : 2);
        for (int r : bits[types]) {
            int d = 1 + 2 * weight(r);
            int norm = d * (d + 1);
            assert(r && limit <= INT64_MAX / norm);
            limit *= norm;
        }
        assert(limit <= INT64_MAX - 4096); // includes the extra signed columns
    }
    void fill_table(int m, int a, Profile h, Profile j, int i = 0, int index = 0) {
        if (i == weight(types)) {
            table[index] = inverse(m, h, j);
            return;
        }
        int r = bits[types][i] & a;
        fill_table(m, a, h, j, i + 1, index);
        // An isolate is summed in transform. A class incident to a marked terminal
        // cannot separate a marked and an extra twin while retaining that terminal.
        if (!r || ((r & m) && (h.present >> r & 1)))
            return;
        j.add(r, 1);
        fill_table(m, a, h, j, i + 1, index + trit_power[i]);
        j.add(r, 1);
        fill_table(m, a, h, j, i + 1, index + 2 * trit_power[i]);
    }
    void transform(int i, int d, int w) {
        assert(d >= 0 && d <= 9 && w >= -1 && w <= 1);
        int step = trit_power[i];
        for (int p = 0; p < n; p += 3 * step)
            for (int j = p; j < p + step; j++) {
                Integer x = work[j], y = work[j + step], z = work[j + 2 * step];
                work[j] = 2 * x;
                work[j + step] = 2 * (d * x + w * y);
                work[j + 2 * step] = d * (d - 1) * x + w * (2 * d - 1) * y + z;
            }
    }
    void calculate(int m, Profile h, int allowed) {
        fill(total.begin(), total.end(), 0);
        for (int u : bits[allowed]) {
            int a = m | u;
            fill(table.begin(), table.end(), 0);
            fill_table(m, a, h.restrict_to(a, types), {});
            if (all_of(table.begin(), table.end(), [](Integer x) { return !x; }))
                continue;
            for (const auto &p : partitions[left ^ a]) {
                work = table;
                int i = 0;
                for (int r : bits[types]) {
                    int d = 1, w = -sign(weight(u & r));
                    for (int b : p.blocks)
                        d += 2 * (weight(b & r) % 2);
                    if (!(r & a)) {
                        d += w;
                        w = 0;
                    }
                    transform(i++, d, w);
                }
                int factor = p.factor * sign(weight(u));
                for (int k = 0; k < n; k++)
                    total[k] += work[k] * factor;
            }
        }
    }
    int allowed(int m, int marked) {
        int result = 0;
        SUBSET(u, left ^ m) {
            bool ok = true;
            for (int r : bits[marked])
                if (weight(r & u) % 2) {
                    ok = false;
                    break;
                }
            if (ok)
                result |= 1 << u;
        }
        return result;
    }
    // Two templates use extra signed columns indexed by subsets of classes 3 and 7.
    // Charge every positive entry of their expansion, retaining the negative entry
    // on the marked star. Coefficients use the basis 1, y, y^2/2 on each axis.
    bool star_template() const {
        // Masks 3, 5, 6, 7, 9, 11 and either 12 or 15.
        return types == 6888 || types == 35560;
    }
    void charge(int m, int h, int o) {
        if (!star_template())
            return;
        constexpr int pair_bit = 1 << 3, triple_bit = 1 << 7;
        if (h & ~(pair_bit | triple_bit))
            return;
        assert((bits[types] == vector<int>{3, 5, 6, 7, 9, 11, types == 6888 ? 12 : 15}));
        for (int k = 0; k < n; k++) {
            int code = k, scale = 1;
            int p[7]; // odd subset counts; even subset counts have all three entries one
            for (int i = 0; i < 7; i++) {
                int d = code % 3;
                p[i] = d != 0;
                if (d != 2)
                    scale *= 2;
                code /= 3;
            }
            int q = p[1] * p[2] * (2 * p[5] + p[4] * p[6]);
            if (!q)
                continue;
            int a = k % 3, b = (k / trit_power[3]) % 3;
            int cost = 0;
            if (m == 7 && h == triple_bit)
                cost = -p[0] * (b != 2);
            if ((m == 1 || m == 2) && !h)
                cost = b == 2;
            if (m == 3 && h == pair_bit && o == pair_bit)
                cost = (a != 2) * p[3];
            if (m == 0 && h == pair_bit && o == pair_bit)
                cost = p[3] + 2 * p[0] * (b == 2);
            if (m == 4 && (h & triple_bit) && !(o & pair_bit))
                cost = (b != 2) * ((o & triple_bit) ? p[0] : 1);
            total[k] -= scale * q * cost;
        }
    }

    // The common scale comes from using 1,y,y^2/2 instead of monomials.
    void check_scale() const {
        for (int k = 0; k < n; k++) {
            int scale = 1 << weight(types);
            for (int j = k; j; j /= 3)
                if (j % 3 == 2)
                    scale /= 2;
            assert(total[k] % scale == 0);
        }
    }

    // For fixed low degrees, a negative terminal-only coefficient can be
    // replaced by a sign reversal using twice as many copies of a parent.
    // The replacement consumes no right sites and introduces no new deficit.
    Integer repair() {
        vector<vector<Integer>> values(16);
        for (int m = 1; m < 16; m++) {
            calculate(m, {}, allowed(m, 0));
            charge(m, 0, 0);
            check_scale();
            values[m] = total;
        }
        Integer changes = 0;
        for (int k = 0; k < n; k++) {
            for (int m = 15; m > 0; m--) {
                if (values[m][k] >= 0)
                    continue;
                Integer cost = -2 * values[m][k];
                int parent = 0;
                for (int i : bits[m]) {
                    int p = m ^ (1 << i);
                    if (p && (!parent || values[p][k] > values[parent][k]))
                        parent = p;
                }
                assert(parent && values[parent][k] >= cost);
                values[parent][k] -= cost;
                values[m][k] = 0;
                changes++;
            }
        }
        return changes;
    }
    void check() {
        Integer count = 0;
        SUBSET(m, left) SUBSET(h, types) {
            int choices = allowed(m, h);
            if (joined[choices] != (left ^ m)) {
                // A forced deletion reduces to a smaller terminal set. None
                // of the extra columns charges a coordinate omitted here.
                if (star_template() && !(h & ~((1 << 3) | (1 << 7)))) {
                    SUBSET(o, h) {
                        fill(total.begin(), total.end(), 0);
                        charge(m, h, o);
                        assert(
                            all_of(total.begin(), total.end(), [](Integer v) { return v == 0; }));
                    }
                }
                continue;
            }
            if (!h && (!m || left == 15))
                continue; // empty mark is constant, terminal-only marks checked below
            SUBSET(o, h) {
                calculate(m, {h, o}, choices);
                charge(m, h, o);
                check_scale();
                assert(*min_element(total.begin(), total.end()) >= 0);
                count += n;
            }
        }
        Integer changes = 0;
        if (left == 15) {
            changes = repair();
            count += 15 * n;
        }
        cout << left << " /";
        for (int r : bits[types])
            cout << " " << r;
        cout << " : " << count << " coefficients, " << changes << " sign reversals" << endl;
    }
};

// For the direct check, print all columns as projected cut rules, then the
// scaled Newton sums evaluated on a concrete graph (one or two sites per class).
void example(Test &test) {
    vector<int> right = bits[test.types];
    if (right.size() <= 6)
        right.push_back(right.front());
    cout << "G";
    for (int r : right)
        cout << " " << r;
    cout << endl;
    for (auto &[key, sides] : rules) {
        auto [a, t, o] = key;
        cout << "R " << a << " " << t << " " << o;
        for (auto [x, y, c] : sides)
            cout << " " << x << " " << y << " " << c;
        cout << endl;
    }
    cout << "C";
    for (int s = 0; s < (16 << right.size()); s++) {
        Profile h;
        vector<int> extra(16);
        for (int i = 0; i < int(right.size()); i++) {
            int r = right[i];
            if (s >> (i + 4) & 1)
                h.add(r, 1);
            else
                extra[r]++;
        }
        test.calculate(s & 15, h, test.allowed(s & 15, h.present));
        Integer value = 0;
        for (int k = 0; k < test.n; k++) {
            int code = k, coefficient = 1;
            for (int r : bits[test.types]) {
                int j = code % 3;
                code /= 3;
                if (!extra[r] ? j != 0 : !j || j > extra[r]) {
                    coefficient = 0;
                    break;
                }
                coefficient *= j == 2 ? 2 : 1;
            }
            value += coefficient * test.total[k];
        }
        cout << " " << value;
    }
    cout << endl;
}

void audit_rules(int types) {
    SUBSET(t, types) {
        int a = joined[t];
        if (!a || (weight(t) == 2 && !(bits[t][0] & bits[t][1])))
            continue;
        SUBSET(o, t) rule(a, t, o);
    }
}

void run(int types, bool audit) {
    for (int a = 1; a < 15; a++) {
        int projected = 0;
        SUBSET(r, a) {
            if (weight(r) >= 2)
                projected |= 1 << r;
        }
        audit_rules(projected);
    }
    audit_rules(types);
    Test test(15, types);
    if (audit)
        example(test);
    else
        test.check();
    rules.clear();
}

int main(int argc, char **argv) {
    initialize();
    bool audit = argc == 2 && string(argv[1]) == "--audit";
    assert(argc == 1 || audit);
    if (!audit) {
        for (int l : {1, 3, 7})
            Test(l, (1 << (l + 1)) - 2).check();
        rules.clear();
    }
    ifstream certificate("squarefree_four.txt");
    assert(certificate);
    int types = 0;
    string line;
    while (getline(certificate, line)) {
        assert(!line.empty());
        bool header = line[0] == 'T';
        istringstream input(header ? line.substr(1) : line);
        vector<int> data;
        for (int i; input >> i;)
            data.push_back(i);
        assert(input.eof());
        if (header) {
            if (types)
                run(types, audit);
            types = 0;
            for (int r : data) {
                assert(r > 0 && r <= 15 && weight(r) >= 2);
                types |= 1 << r;
            }
        } else
            load_change(types, data);
    }
    assert(types);
    run(types, audit);
}
