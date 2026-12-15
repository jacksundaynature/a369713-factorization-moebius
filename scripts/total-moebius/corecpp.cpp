// C++ re-implementation of the support-reduced recurrence (core.py) for
// M(lambda) = mu_{V_lambda}(0hat,1hat).  Vectors are packed 4 bits/colour.
// Usage: corecpp l1 l2 ... ld          -> prints M
//        corecpp -row c1 ... ck A      -> prints M(c1..ck,a) for a=0..A
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <string>
using namespace std;
typedef uint64_t V;
typedef vector<V> MS;
static int D;
static inline int co(V v, int i) { return (v >> (8 * i)) & 255; }
static inline bool le(V a, V b) { for (int i = 0; i < D; i++) if (co(a, i) > co(b, i)) return false; return true; }
static inline int sz(V v) { int s = 0; for (int i = 0; i < D; i++) s += co(v, i); return s; }
static inline int nnz(V v) { int s = 0; for (int i = 0; i < D; i++) s += co(v, i) > 0; return s; }
struct H { size_t operator()(const MS& m) const { size_t h = 1469598103934665603ULL; for (V x : m) { h ^= (size_t)x; h *= 1099511628211ULL; h ^= h >> 29; } return h; } };
// a state = cores (sorted) + sentinel 0xFFFFFFFF + atoms (sorted)
static const V SEP = ~(V)0;
unordered_map<V, vector<MS>> fillcache;
unordered_map<MS, long long, H> wmemo;

const vector<MS>& fillings(V cap) {
    auto it = fillcache.find(cap);
    if (it != fillcache.end()) return it->second;
    vector<V> cores, atoms;
    // enumerate all vectors <= cap
    vector<int> c(D, 0);
    while (true) {
        V v = 0; for (int i = 0; i < D; i++) v |= (V)c[i] << (8 * i);
        int s = sz(v);
        if (s >= 3 && nnz(v) >= 2) cores.push_back(v);
        else if (s == 2) atoms.push_back(v);
        int i = 0;
        while (i < D) { if (c[i] < co(cap, i)) { c[i]++; break; } c[i] = 0; i++; }
        if (i == D) break;
    }
    vector<MS> out;
    vector<V> cs, as;
    int nc = cores.size(), na = atoms.size();
    // recursive enumeration
    struct R {
        static void rec(int i, V rem, vector<V>& cs, vector<V>& as, const vector<V>& cores, const vector<V>& atoms, vector<MS>& out) {
            int nc = cores.size(), na = atoms.size();
            if (i == nc + na) {
                MS m(cs); sort(m.begin(), m.end()); m.push_back(SEP);
                vector<V> a(as); sort(a.begin(), a.end()); m.insert(m.end(), a.begin(), a.end());
                out.push_back(m); return;
            }
            rec(i + 1, rem, cs, as, cores, atoms, out);
            if (i < nc) {
                V v = cores[i]; V r = rem; int k = 0;
                while (le(v, r)) { r -= v; k++; cs.push_back(v); rec(i + 1, r, cs, as, cores, atoms, out); }
                for (int j = 0; j < k; j++) cs.pop_back();
            } else {
                V v = atoms[i - nc];
                if (le(v, rem)) { as.push_back(v); rec(i + 1, rem - v, cs, as, cores, atoms, out); as.pop_back(); }
            }
        }
    };
    R::rec(0, cap, cs, as, cores, atoms, out);
    (void)nc; (void)na;
    return fillcache[cap] = out;
}

static MS normal(const MS& P) {
    // permute colours: sort columns by (sorted column, column) descending
    vector<pair<pair<vector<int>, vector<int>>, int>> cols;
    for (int i = 0; i < D; i++) {
        vector<int> col; for (V v : P) col.push_back(co(v, i));
        vector<int> sc(col); sort(sc.begin(), sc.end());
        cols.push_back({{sc, col}, i});
    }
    sort(cols.begin(), cols.end(), [](auto& a, auto& b) { return a.first > b.first; });
    MS Q;
    for (V v : P) { V w = 0; for (int j = 0; j < D; j++) w |= (V)co(v, cols[j].second) << (8 * j); Q.push_back(w); }
    sort(Q.begin(), Q.end());
    return Q;
}

long long W(const MS& P0) {
    if (P0.empty()) return 1;
    MS P = normal(P0);
    auto it = wmemo.find(P);
    if (it != wmemo.end()) return it->second;
    // predecessors
    unordered_set<MS, H> states; { MS e; e.push_back(SEP); states.insert(e); }
    for (V B : P) {
        const vector<MS>& fl = fillings(B);
        unordered_set<MS, H> nw;
        for (const MS& s1 : states) {
            auto p1 = find(s1.begin(), s1.end(), SEP);
            for (const MS& s2 : fl) {
                auto p2 = find(s2.begin(), s2.end(), SEP);
                // atoms disjoint?
                bool clash = false;
                for (auto a = p1 + 1; a != s1.end() && !clash; ++a)
                    for (auto b = p2 + 1; b != s2.end(); ++b) if (*a == *b) { clash = true; break; }
                if (clash) continue;
                vector<V> c(s1.begin(), p1); c.insert(c.end(), s2.begin(), p2); sort(c.begin(), c.end());
                vector<V> a(p1 + 1, s1.end()); a.insert(a.end(), p2 + 1, s2.end()); sort(a.begin(), a.end());
                c.push_back(SEP); c.insert(c.end(), a.begin(), a.end());
                nw.insert(c);
            }
        }
        states.swap(nw);
    }
    long long tot = 0;
    for (const MS& s : states) {
        auto p = find(s.begin(), s.end(), SEP);
        MS Q(s.begin(), p); int na = s.end() - p - 1;
        if (na == 0 && Q == P) continue;
        long long val = W(Q);
        tot += (na & 1) ? -val : val;
    }
    wmemo[P] = -tot;
    return -tot;
}

long long totalmu(vector<int> lam) {
    sort(lam.rbegin(), lam.rend());
    while (!lam.empty() && lam.back() == 0) lam.pop_back();
    int n = 0; for (int x : lam) n += x;
    if (n <= 1) return 1;
    if (n == 2) return -1;
    if (lam.size() == 1) return 0;
    V top = 0; for (size_t i = 0; i < lam.size(); i++) top |= (V)lam[i] << (8 * i);
    return W(MS{top});
}

int main(int argc, char** argv) {
    if (argc > 1 && string(argv[1]) == "-row") {
        vector<int> c; for (int i = 2; i < argc - 1; i++) c.push_back(atoi(argv[i]));
        int A = atoi(argv[argc - 1]);
        D = c.size() + 1;
        for (int a = 0; a <= A; a++) {
            // free colour placed first; do not sort (normal() handles symmetry)
            vector<int> lam; lam.push_back(a); for (int x : c) lam.push_back(x);
            int n = 0, nz = 0; for (int x : lam) { n += x; nz += x > 0; }
            long long M;
            if (n <= 2 || nz == 1) { int dd = D; M = totalmu(lam); D = dd; }
            else { V top = 0; for (int i = 0; i < D; i++) top |= (V)lam[i] << (8 * i); M = W(MS{top}); }
            printf("{\"a\": %d, \"M\": %lld}\n", a, M); fflush(stdout);
        }
        return 0;
    }
    vector<int> lam; for (int i = 1; i < argc; i++) lam.push_back(atoi(argv[i]));
    D = lam.size();
    printf("%lld\n", totalmu(lam));
    return 0;
}
