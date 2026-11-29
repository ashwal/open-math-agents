#pragma once
// Exhaustive constraint search for sixteen trisecants after the nine bisecants
// are fixed.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
struct Bits {
  array<uint64_t, 3> w{};
  void add(int x) { w[x / 64] |= uint64_t(1) << (x % 64); }
  void del(int x) { w[x / 64] &= ~(uint64_t(1) << (x % 64)); }
  bool has(int x) const { return w[x / 64] & (uint64_t(1) << (x % 64)); }
  int num() const {
    return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
           __builtin_popcountll(w[2]);
  }
  bool empty() const { return !(w[0] | w[1] | w[2]); }
  int pop() {
    int k = w[0] ? 0 : w[1] ? 1 : 2, i = __builtin_ctzll(w[k]);
    w[k] &= w[k] - 1;
    return k * 64 + i;
  }
};
Bits operator&(Bits u, Bits v) {
  for (int k = 0; k < 3; k++)
    u.w[k] &= v.w[k];
  return u;
}
Bits minus(Bits u, Bits v) {
  for (int k = 0; k < 3; k++)
    u.w[k] &= ~v.w[k];
  return u;
}
struct State {
  Bits av, sel;
  array<uint8_t, 183> b{};
};
struct P {
  int x, y, z;
};
array<Bits, 183> pen;
array<array<int, 14>, 183> pts;
array<int, 183> a, markMask, base;
array<array<int, 14>, 9> side;
int lim;
uint64_t nodes = 0;
auto started = chrono::steady_clock::now();
void take(State &s, int l) {
  s.av.del(l);
  s.sel.add(l);
  for (int p : pts[l])
    s.b[p]++;
}
constexpr int bit(int n) { return 1 << n; }
int least(int z) { return __builtin_ctz(z); }
int most(int z) { return 31 - __builtin_clz(z); }
int mark(int p, int b) { return (b - a[p] + 30) % 3 == 0; }
int vval(int p, int b) { return (b + 2 * a[p] + mark(p, b) - 1) / 3; }
int cost(int p, int b) {
  int v = vval(p, b);
  return v * (v - 1) / 2;
}
int packed(int p, int b) { return 5 * mark(p, b) + vval(p, b) - 1; }
const int VALID = 7 | (7 << 5) | (7 << 10);
int flip[8192][13];
int step(int dp, int p, int mask) {
  int out = 0;
  while (mask) {
    int b = least(mask);
    mask &= mask - 1;
    out |= dp << packed(p, b);
  }
  return out & VALID;
}
int search(State s) {
  if ((++nodes & 2047) == 0 &&
      chrono::duration<double>(chrono::steady_clock::now() - started).count() >
          lim)
    return -1;
  array<int, 183> dom;
  Bits branch;
  while (true) {
    int r = 16 - s.sel.num();
    if (r < 0 || s.av.num() < r)
      return 0;
    for (int p = 0; p < 183; p++) {
      int low = s.b[p], hi = low + min(r, (s.av & pen[p]).num());
      dom[p] =
          base[p] & ((1 << (min(hi, 16) + 1)) - 1) & ~((1 << min(low, 17)) - 1);
      if (!dom[p])
        return 0;
    }
    // The sum of the indicators and of the side weights on each bisecant are
    // both 2.
    for (int i = 0; i < 9; i++) {
      int pre[15], suf[15];
      pre[0] = 1;
      suf[14] = 1;
      for (int k = 0; k < 14; k++) {
        int p = side[i][k];
        pre[k + 1] = step(pre[k], p, dom[p]);
      }
      if (!(pre[14] & bit(12)))
        return 0;
      for (int k = 13; k >= 0; k--) {
        int p = side[i][k];
        suf[k] = step(suf[k + 1], p, dom[p]);
      }
      for (int k = 0; k < 14; k++) {
        int p = side[i][k], d = dom[p];
        while (d) {
          int b = least(d);
          d &= d - 1;
          int goal = 12 - packed(p, b);
          if (!(pre[k] & flip[suf[k + 1]][goal]))
            dom[p] &= ~bit(b);
        }
        if (!dom[p])
          return 0;
      }
    }
    int loM = 0, hiM = 0, loG = 0, hiG = 0;
    for (int p = 0; p < 183; p++) {
      int d = dom[p], m = d & markMask[p];
      loM += d == m;
      hiM += !!m;
      loG += cost(p, least(d));
      hiG += cost(p, most(d));
    }
    if (loM > 34 || hiM < 34 || loG > 12 || hiG < 12)
      return 0;
    for (int p = 0; p < 183; p++) {
      int d = dom[p], m = d & markMask[p];
      int low = cost(p, least(d)), high = cost(p, most(d));
      if (m && m != d) {
        if (loM == 34)
          dom[p] &= ~markMask[p];
        if (hiM == 34)
          dom[p] &= markMask[p];
      }
      d = dom[p];
      while (d) {
        int b = least(d);
        d &= d - 1;
        int c = cost(p, b);
        if (loG - low + c > 12 || hiG - high + c < 12)
          dom[p] &= ~bit(b);
      }
      if (!dom[p])
        return 0;
    }
    int best = 184;
    bool changed = false;
    branch = s.av;
    for (int p = 0; p < 183; p++) {
      Bits av = s.av & pen[p];
      int n = av.num();
      if (!n)
        continue;
      if (most(dom[p]) == s.b[p]) {
        s.av = ::minus(s.av, av);
        changed = true;
        continue;
      }
      if (least(dom[p]) == s.b[p] + n) {
        while (!av.empty())
          take(s, av.pop());
        changed = true;
        break;
      }
      if (!(dom[p] & bit(s.b[p])) && n < best) {
        best = n;
        branch = av;
      }
    }
    if (!changed)
      break;
  }
  if (s.sel.num() == 16) {
    int k = 0;
    for (int p = 0; p < 183; p++)
      k += mark(p, s.b[p]);
    if (k != 34)
      return 0;
    for (int p = 0; p < 183; p++)
      if (mark(p, s.b[p]))
        printf(" %d", p);
    puts("");
    return 1;
  }
  while (!branch.empty()) {
    int l = branch.pop();
    State t = s;
    take(t, l);
    int e = search(t);
    if (e)
      return e;
    s.av.del(l);
  }
  return 0;
}
