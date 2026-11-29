#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using V = array<int, 3>;
using Poly = vector<int>;
using Sig = array<int, 6>;
using U = uint64_t;
int det[183][183][183];
V pt[183];
int inv[13], idx[13][13][13];
int residue(int z) { return (z % 13 + 13) % 13; }
void setup() {
  int n = 0;
  for (int x = 0; x < 13; x++)
    for (int y = 0; y < 13; y++)
      pt[n++] = {1, x, y};
  for (int x = 0; x < 13; x++)
    pt[n++] = {0, 1, x};
  pt[n++] = {0, 0, 1};
  for (int x = 1; x < 13; x++)
    for (int y = 1; y < 13; y++)
      if (x * y % 13 == 1)
        inv[x] = y;
  for (int p = 0; p < 183; p++)
    for (int m = 1; m < 13; m++)
      idx[m * pt[p][0] % 13][m * pt[p][1] % 13][m * pt[p][2] % 13] = p;
  for (int a = 0; a < 183; a++)
    for (int b = 0; b < 183; b++)
      for (int c = 0; c < 183; c++) {
        int s = 0;
        for (int k = 0; k < 3; k++)
          s += pt[a][k] * (pt[b][(k + 1) % 3] * pt[c][(k + 2) % 3] -
                           pt[b][(k + 2) % 3] * pt[c][(k + 1) % 3]);
        det[a][b][c] = residue(s);
      }
}
struct Result {
  U key;
  int stabilizer, t, cap, adjoin;
};
Result classify(Poly S) {
  int ksz = S.size();
  int d[9]{}, pair[9][9]{};
  vector<array<int, 3>> tri;
  for (int i = 0; i < ksz; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++)
        if (!det[S[i]][S[j]][S[k]]) {
          tri.push_back({i, j, k});
          for (int x : {i, j, k})
            ++d[x];
          for (int x : {i, j, k})
            for (int y : {i, j, k})
              if (x < y) {
                assert(!pair[x][y]);
                pair[x][y] = 1;
              }
        }
  array<Sig, 9> sig{};
  for (int i = 0; i < ksz; i++) {
    sig[i][0] = d[i];
    for (int j = 0; j < ksz; j++)
      if (pair[min(i, j)][max(i, j)])
        ++sig[i][1 + d[j]];
  }
  int cap = 1;
  for (int i = 0; i < ksz; i++)
    if (d[i] > 2)
      cap = 0;
  vector<int> color(ksz), orders(ksz);
  iota(orders.begin(), orders.end(), 0);
  sort(orders.begin(), orders.end(),
       [&](int a, int b) { return sig[a] < sig[b]; });
  for (int k = 1; k < ksz; k++)
    color[orders[k]] =
        color[orders[k - 1]] + (sig[orders[k - 1]] != sig[orders[k]]);
  // Rarest signature classes first; within equal frequency sort by the
  // invariant color.
  int freq[9]{};
  for (int c : color)
    ++freq[c];
  for (int &c : color)
    c = 9 * freq[c] + c;
  sort(orders.begin(), orders.end(),
       [&](int a, int b) { return color[a] < color[b]; });
  U best = ~U(0);
  array<int, 4> tier{100, 100, 100, 100};
  int multiplicity = 0;
  for (int i : orders) {
    if (color[i] > tier[0])
      break;
    for (int j : orders) {
      if (j == i)
        continue;
      if (array<int, 2>{color[i], color[j]} > array<int, 2>{tier[0], tier[1]})
        break;
      for (int k : orders) {
        int a = S[i], b = S[j], c = S[k];
        if (!det[a][b][c])
          continue;
        if (array<int, 3>{color[i], color[j], color[k]} >
            array<int, 3>{tier[0], tier[1], tier[2]})
          break;
        for (int e : orders) {
          array<int, 4> t{color[i], color[j], color[k], color[e]};
          if (t > tier)
            break;
          int h = S[e], u = det[b][c][h], v = det[c][a][h], w = det[a][b][h];
          if (!u || !v || !w)
            continue;
          U key = 0;
          array<int, 5> rest{};
          int n = 0;
          for (int z : S)
            if (z != a && z != b && z != c && z != h)
              rest[n++] =
                  idx[det[b][c][z] * inv[u] % 13][det[c][a][z] * inv[v] % 13]
                     [det[a][b][z] * inv[w] % 13];
          assert(n == ksz - 4);
          sort(rest.begin(), rest.begin() + n);
          for (int q = 0; q < n; q++)
            key = key * 183 + rest[q];
          if (t < tier || key < best) {
            tier = t;
            best = key;
            multiplicity = 1;
          } else if (key == best)
            ++multiplicity;
        }
      }
    }
  }
  assert(best != ~U(0));
  int ext = 0;
  for (int z = 0; z < 183; z++) {
    if (find(S.begin(), S.end(), z) != S.end())
      continue;
    bool ok = true;
    for (auto T : tri)
      if (!det[S[T[0]]][S[T[1]]][z]) {
        ok = false;
        break;
      }
    ext += ok;
  }
  return {best, multiplicity, int(tri.size()), cap, ext};
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  int k = atoi(argv[1]);
  if (k < 5 || k > 9)
    return 2;
  setup();
  long long G = 183LL * 182 * 169 * 144, total = 0, next = 0;
  unordered_set<U> seen;
  int t;
  while (scanf("%d", &t) == 1) {
    Poly S(k);
    for (int &x : S) {
      assert(scanf("%d", &x) == 1 && x >= 0 && x < 183);
    }
    assert(set<int>(S.begin(), S.end()).size() == k);
    auto r = classify(S);
    assert(t == r.t && G % r.stabilizer == 0 && seen.insert(r.key).second);
    total += G / r.stabilizer;
    next += G / r.stabilizer * r.adjoin;
  }
  printf("%d %zu %lld %lld\n", k, seen.size(), total, next);
}
