// Independent projective-coordinate search for 22 lines with prescribed pencil multiplicities.
// Input is a high-pencil subset represented by the affine coordinates u in [1,11] on u+v+1=0.
// Set a positive first argument to enable the precise zero count. Running with 0 omits that
// test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Bits {
    array<uint64_t, 3> w{};
    void add(int v) { w[v / 64] |= uint64_t(1) << (v % 64); }
    void del(int v) { w[v / 64] &= ~(uint64_t(1) << (v % 64)); }
    bool has(int v) const { return w[v / 64] & (uint64_t(1) << (v % 64)); }
    int size() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]);
    }
    bool empty() const { return !(w[0] | w[1] | w[2]); }
    int pop() {
        int k = w[0] ? 0 : (w[1] ? 1 : 2);
        int r = __builtin_ctzll(w[k]);
        w[k] &= w[k] - 1;
        return k * 64 + r;
    }
};
Bits operator&(Bits a, Bits b) {
    for (int i = 0; i < 3; i++)
        a.w[i] &= b.w[i];
    return a;
}
Bits operator|(Bits a, Bits b) {
    for (int i = 0; i < 3; i++)
        a.w[i] |= b.w[i];
    return a;
}
Bits without(Bits a, Bits b) {
    for (int i = 0; i < 3; i++)
        a.w[i] &= ~b.w[i];
    return a;
}
struct Triple {
    int x, y, z;
};
vector<Triple> points, candidates;
vector<Bits> incidence, pencils;
Bits edge, interior;
int goalZeros, restrictZeros;
uint64_t tree = 0;
int answer[22];
bool visit(int depth, Bits available, array<Bits, 5> byCount) {
    tree++;
    Bits obligations = (byCount[0] & edge) | (byCount[2] & interior);
    int Z = (interior & byCount[0]).size();
    if (restrictZeros && (Z < goalZeros || Z > goalZeros + 11 * (22 - depth)))
        return false;
    if (depth == 22)
        return obligations.empty() && (!restrictZeros || Z == goalZeros);
    if (available.size() < 22 - depth)
        return false;
    Bits trial = available;
    int best = available.size() + 1;
    while (!obligations.empty()) {
        int p = obligations.pop();
        Bits options = available & pencils[p];
        int n = options.size();
        if (n == 0)
            return false;
        if (n < best) {
            best = n;
            trial = options;
        }
    }
    while (!trial.empty()) {
        int v = trial.pop();
        available.del(v);
        auto next = byCount;
        Bits hits = incidence[v];
        for (int i = 1; i <= 4; i++)
            next[i] = without(byCount[i], hits) | (byCount[i - 1] & hits);
        next[0] = without(byCount[0], hits);
        Bits saturated = (edge & byCount[1] & hits) | (interior & byCount[3] & hits);
        Bits allow = available;
        while (!saturated.empty())
            allow = without(allow, pencils[saturated.pop()]);
        answer[depth] = v;
        if (visit(depth + 1, allow, next))
            return true;
    }
    return false;
}
int main(int argc, char **argv) {
    if (argc != 8 && argc != 9)
        return 2;
    restrictZeros = atoi(argv[1]);
    int required = argc - 2;
    if (required != 6 && required != 7)
        return 2;
    goalZeros = required == 7 ? 8 : 9;
    vector<int> requiredU;
    for (int i = 2; i < argc; i++)
        requiredU.push_back(atoi(argv[i]));
    // Every point has one homogeneous representative with first nonzero coordinate one.
    for (int y = 0; y < 13; y++)
        for (int z = 0; z < 13; z++)
            points.push_back({1, y, z});
    for (int z = 0; z < 13; z++)
        points.push_back({0, 1, z});
    points.push_back({0, 0, 1});
    // All lines avoiding the triangle vertices have unique normalized coefficients [u,v,1].
    // Invert the enumeration order from the primary program.
    for (int v = 12; v > 0; v--)
        for (int u = 12; u > 0; u--)
            candidates.push_back({u, v, 1});
    incidence.resize(144);
    pencils.resize(183);
    vector<int> count(183);
    Bits available;
    int depth = 0;
    for (int v = 0; v < 144; v++) {
        auto L = candidates[v];
        bool atHigh = (L.x + L.y + L.z) % 13 == 0;
        bool chosen =
            atHigh && find(requiredU.begin(), requiredU.end(), L.x) != requiredU.end();
        if (chosen)
            answer[depth++] = v;
        if (!atHigh)
            available.add(v);
        for (int i = 0; i < 183; i++) {
            auto p = points[i];
            int nz = (p.x != 0) + (p.y != 0) + (p.z != 0);
            if (nz < 2 || (p.x == 1 && p.y == 1 && p.z == 1))
                continue;
            (nz == 2 ? edge : interior).add(i);
            if ((p.x * L.x + p.y * L.y + p.z * L.z) % 13 == 0) {
                incidence[v].add(i);
                pencils[i].add(v);
                count[i] += chosen;
            }
        }
    }
    if (depth != required || edge.size() != 36 || interior.size() != 143)
        return 3;
    array<Bits, 5> byCount;
    for (int p = 0; p < 183; p++)
        if (edge.has(p) || interior.has(p)) {
            if (count[p] > 1)
                return 4;
            byCount[count[p]].add(p);
        }
    bool sat = visit(depth, available, byCount);
    printf("%s %llu\n", sat ? "SAT" : "UNSAT", static_cast<unsigned long long>(tree));
    if (sat) {
        for (int i = 0; i < 22; i++) {
            auto p = candidates[answer[i]];
            printf("%d,%d ", p.x, p.y);
        }
        puts("");
    }
}
