// Exhaustive constraint search for the trisecants after the six bisecants and
// their distinguished multiple intersections are fixed.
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
  array<int, 6> flag;
};
struct P {
  int x, y, z;
};
array<Bits, 183> pen;
array<array<int, 14>, 183> pts;
array<int, 183> a, owner, loMark, base;
array<array<int, 14>, 6> side;
array<int, 6> bl;
int pointBudget, lim;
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
struct Offer {
  int val = 100000, kind = 0, idx = -1;
  Bits choices;
};
int search(State s) {
  if ((++nodes & 1023) == 0 &&
      chrono::duration<double>(chrono::steady_clock::now() - started).count() >
          lim)
    return -1;
  array<int, 183> dom;
  Offer offer;
  while (true) {
    int r = 19 - s.sel.num();
    if (r < 0 || s.av.num() < r)
      return 0;
    int budget = 0;
    for (int p = 0; p < 183; p++)
      if (!a[p])
        budget += s.b[p] > 7 ? 3 : (s.b[p] > 4);
    if (budget > pointBudget)
      return 0;
    for (int p = 0; p < 183; p++) {
      int low = s.b[p], hi = low + min(r, (s.av & pen[p]).num());
      int d = base[p];
      if (a[p] == 1) {
        int f = s.flag[owner[p]];
        d = f == p    ? (bit(4) | bit(5))
            : f == -1 ? (bit(1) | bit(2) | bit(4) | bit(5))
                      : (bit(1) | bit(2));
      } else if (!a[p]) {
        int used = low > 7 ? 3 : (low > 4), room = pointBudget - budget + used;
        if (room < 3)
          d &= (1 << 8) - 1;
        if (room < 1)
          d &= (1 << 5) - 1;
      }
      dom[p] = d & ((1 << (min(hi, 12) + 1)) - 1) & ~((1 << min(low, 13)) - 1);
      if (!dom[p])
        return 0;
    }
    bool again = false;
    offer = Offer{};
    for (int i = 0; i < 6; i++) {
      int fixed = 0, maybe = 0, spots = 0, last = -1, forced = -1;
      for (int p : side[i]) {
        int d = dom[p], m = d & loMark[p];
        fixed += m == d;
        maybe += m != 0;
        if (s.flag[i] == -1 && a[p] == 1 && (d & (bit(4) | bit(5)))) {
          spots++;
          last = p;
          if (!(d & (bit(1) | bit(2)))) {
            if (forced != -1)
              return 0;
            forced = p;
          }
        }
      }
      if (fixed > 2 || maybe < 2)
        return 0;
      if (s.flag[i] == -1) {
        if (!spots)
          return 0;
        if (spots == 1 || forced >= 0) {
          s.flag[i] = forced >= 0 ? forced : last;
          again = true;
          break;
        }
        if (spots < offer.val) {
          offer.val = spots;
          offer.kind = 1;
          offer.idx = i;
        }
      }
      if (fixed == 2 || maybe == 2)
        for (int p : side[i]) {
          int m = dom[p] & loMark[p];
          if (m && m != dom[p])
            dom[p] &= (fixed == 2 ? ~loMark[p] : loMark[p]);
        }
    }
    if (again)
      continue;
    int fixed = 0, maybe = 0;
    for (int p = 0; p < 183; p++) {
      if (!dom[p])
        return 0;
      int m = dom[p] & loMark[p];
      fixed += m == dom[p];
      maybe += m != 0;
    }
    if (fixed > 34 || maybe < 34)
      return 0;
    if (fixed == 34 || maybe == 34)
      for (int p = 0; p < 183; p++) {
        int m = dom[p] & loMark[p];
        if (m && m != dom[p])
          dom[p] &= fixed == 34 ? ~loMark[p] : loMark[p];
      }
    bool changed = false;
    for (int p = 0; p < 183; p++) {
      Bits avail = s.av & pen[p];
      int n = avail.num();
      if (!n)
        continue;
      if (most(dom[p]) == s.b[p]) {
        s.av = ::minus(s.av, avail);
        changed = true;
        continue;
      }
      if (least(dom[p]) == s.b[p] + n) {
        while (!avail.empty())
          take(s, avail.pop());
        changed = true;
        break;
      }
      if (!(dom[p] & bit(s.b[p])) && n < offer.val) {
        offer.val = n;
        offer.kind = 2;
        offer.idx = p;
        offer.choices = avail;
      }
    }
    if (!changed)
      break;
  }
  if (s.sel.num() == 19) {
    for (int i = 0; i < 6; i++)
      if (s.flag[i] == -1)
        return 0;
    int count = 0;
    for (int p = 0; p < 183; p++) {
      int m = bit(s.b[p]);
      if (!(m & dom[p]))
        return 0;
      count += !!(m & loMark[p]);
    }
    if (count != 34)
      return 0;
    for (int i = 0; i < 183; i++)
      if (s.sel.has(i))
        printf(" %d", i);
    puts("");
    return 1;
  }
  if (offer.kind == 1) {
    int i = offer.idx;
    for (int p : side[i])
      if (a[p] == 1 && (dom[p] & (bit(4) | bit(5)))) {
        State t = s;
        t.flag[i] = p;
        int e = search(t);
        if (e)
          return e;
      }
    return 0;
  }
  Bits opts = offer.kind == 2 ? offer.choices : s.av;
  while (!opts.empty()) {
    int l = opts.pop();
    State t = s;
    take(t, l);
    int e = search(t);
    if (e)
      return e;
    s.av.del(l);
  }
  return 0;
}
int main(int argc, char **argv) {
  if (argc < 8)
    return 2;
  lim = atoi(argv[1]);
  vector<P> all;
  for (int y = 0; y < 13; y++)
    for (int z = 0; z < 13; z++)
      all.push_back({1, y, z});
  for (int z = 0; z < 13; z++)
    all.push_back({0, 1, z});
  all.push_back({0, 0, 1});
  State s;
  s.flag.fill(-1);
  for (int l = 0; l < 183; l++) {
    s.av.add(l);
    int k = 0;
    for (int p = 0; p < 183; p++) {
      auto x = all[p], y = all[l];
      if ((x.x * y.x + x.y * y.y + x.z * y.z) % 13 == 0) {
        pts[l][k++] = p;
        pen[p].add(l);
      }
    }
    if (k != 14)
      return 3;
  }
  for (int k = 0; k < 6; k++) {
    int l = atoi(argv[2 + k]);
    bl[k] = l;
    s.av.del(l);
    side[k] = pts[l];
    for (int p : side[k]) {
      a[p]++;
      owner[p] = k;
    }
  }
  int groups = 6;
  for (int i = 8; i < argc; i++) {
    int p = atoi(argv[i]);
    groups -= a[p] - 1;
    for (int k = 0; k < 6; k++)
      if (pen[p].has(bl[k]))
        s.flag[k] = p;
  }
  pointBudget = 6 - groups;
  for (int p = 0; p < 183; p++) {
    int mask = 0;
    for (int k = 0; k < 13; k++)
      if (k % 3 == a[p] % 3)
        mask |= bit(k);
    loMark[p] = mask;
    if (a[p] == 0)
      base[p] = bit(0) | bit(1) | bit(3) | bit(4) | bit(6) | bit(7) | bit(9) |
                bit(10);
    if (a[p] >= 2) {
      bool flagged = s.flag[owner[p]] == p;
      if (a[p] == 3) {
        if (!flagged)
          return 4;
        base[p] = bit(0) | bit(1);
      }
      if (a[p] == 2)
        base[p] = flagged ? (bit(2) | bit(3)) : bit(0);
      if (!flagged)
        s.av = ::minus(s.av, pen[p]);
    }
  }
  int res = search(s);
  printf(
      "result %d nodes %llu time %.3f\n", res, (unsigned long long)nodes,
      chrono::duration<double>(chrono::steady_clock::now() - started).count());
}
