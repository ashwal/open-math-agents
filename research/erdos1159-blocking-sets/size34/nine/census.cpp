// Projective orbit generation by deleting a vertex of maximal invariant color.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using A = array<int, 9>;
using K = uint64_t;
struct P {
  int x, y, z;
};
P p[183];
unsigned char dets[183][183][183], normId[13][13][13];
int inv[13];
int idx(int i, int j, int k) { return dets[i][j][k]; }
void init() {
  int n = 0;
  for (int a = 0; a < 13; a++)
    for (int b = 0; b < 13; b++)
      p[n++] = {1, a, b};
  for (int b = 0; b < 13; b++)
    p[n++] = {0, 1, b};
  p[n++] = {0, 0, 1};
  for (int i = 1; i < 13; i++)
    for (int j = 1; j < 13; j++)
      if (i * j % 13 == 1)
        inv[i] = j;
  for (int i = 0; i < 183; i++)
    for (int s = 1; s < 13; s++)
      normId[s * p[i].x % 13][s * p[i].y % 13][s * p[i].z % 13] = i;
  for (int i = 0; i < 183; i++)
    for (int j = 0; j < 183; j++)
      for (int k = 0; k < 183; k++) {
        auto a = p[i], b = p[j], c = p[k];
        int z = a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x) +
                a.z * (b.x * c.y - b.y * c.x);
        dets[i][j][k] = (z % 13 + 13) % 13;
      }
}
struct Hyper {
  int n = 0;
  array<array<int, 3>, 12> t{};
  A deg{};
  void add(int a, int b, int c) {
    t[n++] = {a, b, c};
    deg[a]++;
    deg[b]++;
    deg[c]++;
  }
};
K canonical(A B, int k, Hyper const &h) {
  array<uint64_t, 9> sig{};
  for (int j = 0; j < k; j++)
    sig[j] = K(h.deg[j]) << 59;
  for (int n = 0; n < h.n; n++)
    for (int i = 0; i < 3; i++) {
      int a = h.deg[h.t[n][(i + 1) % 3]], b = h.deg[h.t[n][(i + 2) % 3]];
      if (a > b)
        swap(a, b);
      sig[h.t[n][i]] += K(1) << (3 * (b * (b - 1) / 2 + a - 1));
    }
  if (k > 5 && sig[k - 1] != *max_element(sig.begin(), sig.begin() + k))
    return UINT64_MAX;
  A rank{};
  for (int i = 0; i < k; i++)
    for (int j = 0; j < k; j++)
      rank[i] += sig[j] < sig[i];
  int best = 99999;
  K key = UINT64_MAX;
  for (int i = 0; i < k; i++)
    if (rank[i] * 1000 <= best)
      for (int j = 0; j < k; j++)
        if (i != j && rank[i] * 1000 + rank[j] * 100 <= best)
          for (int l = 0; l < k; l++)
            if (idx(B[i], B[j], B[l])) {
              int base = rank[i] * 1000 + rank[j] * 100 + rank[l] * 10;
              if (base > best)
                continue;
              for (int m = 0; m < k; m++) {
                int val = base + rank[m];
                if (val > best)
                  continue;
                int x = idx(B[j], B[l], B[m]), y = idx(B[l], B[i], B[m]),
                    z = idx(B[i], B[j], B[m]);
                if (!x || !y || !z)
                  continue;
                int r[5], n = 0;
                for (int u = 0; u < k; u++)
                  if (u != i && u != j && u != l && u != m)
                    r[n++] = normId[idx(B[j], B[l], B[u]) * inv[x] % 13]
                                   [idx(B[l], B[i], B[u]) * inv[y] % 13]
                                   [idx(B[i], B[j], B[u]) * inv[z] % 13];
                sort(r, r + n);
                K q = 0;
                for (int t = 0; t < n; t++)
                  q = q * 256 + r[t];
                if (val < best || q < key) {
                  key = q;
                  best = val;
                }
              }
            }
  return key;
}
int main(int argc, char **argv) {
  init();
  int last = argc > 1 ? atoi(argv[1]) : 9;
  vector<A> old{A{0, 14, 169, 182}};
  for (int k = 5; k <= last; k++) {
    vector<A> next;
    unordered_set<K> keys;
    int profile[13] = {};
    for (auto B : old) {
      Hyper h;
      for (int i = 0; i < k - 1; i++)
        for (int j = 0; j < i; j++)
          for (int l = 0; l < j; l++)
            if (!idx(B[i], B[j], B[l]))
              h.add(i, j, l);
      bool bad[183] = {};
      for (int i = 0; i < k - 1; i++)
        bad[B[i]] = true;
      for (int i = 0; i < h.n; i++) {
        auto a = h.t[i];
        for (int x = 0; x < 183; x++)
          if (!idx(B[a[0]], B[a[1]], x))
            bad[x] = true;
      }
      for (int x = 0; x < 183; x++)
        if (!bad[x]) {
          Hyper g = h;
          B[k - 1] = x;
          for (int i = 0; i < k - 1; i++)
            for (int j = 0; j < i; j++)
              if (!idx(B[i], B[j], x))
                g.add(i, j, k - 1);
          K q = canonical(B, k, g);
          if (q == UINT64_MAX || !keys.insert(q).second)
            continue;
          next.push_back(B);
          profile[g.n]++;
          if (k == last) {
            printf("%d", g.n);
            for (int i = 0; i < k; ++i)
              printf(" %d", B[i]);
            puts("");
          }
        }
    }
    fprintf(stderr, "%d: %zu |", k, next.size());
    for (int n : profile)
      fprintf(stderr, " %d", n);
    fprintf(stderr, "\n");
    fflush(stderr);
    old = std::move(next);
  }
}
