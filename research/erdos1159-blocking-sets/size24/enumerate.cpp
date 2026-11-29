#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
// Batch of affine-linear systems over F13 for fixed first column coefficients.
constexpr int X = 9, U = 8, V = 5;
int nc, nu, nv, nres, x[X], n[X], a[X], ixU[U], ixV[V];
int B[X][U + 1], C[X][U + 1], D[X][V], E[20][U + 1];
int b[X], c[X], ub[U], vc[V], base[X];
int values[X][13][13], possible[X][13], bs[X];
uint64_t second, third, success[15];
int mod(int k) { return (k % 13 + 13) % 13; }
int get() {
    int n;
    if (scanf("%d", &n) != 1)
        exit(2);
    return n;
}
void check() {
    int ys[X];
    for (int i = 0; i < nc; i++) {
        ys[i] = values[i][b[i]][c[i]];
        if (!ys[i])
            return;
    }
    ++third;
    printf("array");
    for (int i = 0; i < nc; i++)
        printf(" %d", ys[i]);
    puts("");
    int largest = 0, hist[13];
    for (int m = 0; m < 13; m++) {
        unsigned cover = 0;
        int rot[X];
        for (int i = 0; i < nc; i++) {
            int k = (13 - m * x[i] % 13) % 13, t = ys[i];
            rot[i] = ((t << k) | (t >> (13 - k))) & 8191;
            cover |= rot[i];
        }
        if (cover != 8191)
            return;
        memset(hist, 0, sizeof(hist));
        for (int i = 0; i < nc; i++)
            for (int s = rot[i]; s; s &= s - 1)
                ++hist[__builtin_ctz(s)];
        largest = std::max(largest, *std::max_element(hist, hist + 13));
    }
    ++success[largest];
}
void loopV(int j) {
    if (j < nv) {
        int i = ixV[j], d = possible[i][b[i]];
        for (; d; d &= d - 1) {
            vc[j] = __builtin_ctz(d);
            loopV(j + 1);
        }
        return;
    }
    for (int i = 0; i < nc; i++) {
        int z = base[i];
        for (int k = 0; k < nv; k++)
            z += D[i][k] * vc[k];
        c[i] = z % 13;
        if (!values[i][b[i]][c[i]])
            return;
    }
    check();
}
inline int expr(int *coeff) {
    int z = coeff[0];
    for (int k = 0; k < nu; k++)
        z += coeff[k + 1] * ub[k];
    return z % 13;
}
void loopU(int j) {
    if (j < nu) {
        int d = bs[ixU[j]];
        for (; d; d &= d - 1) {
            ub[j] = __builtin_ctz(d);
            loopU(j + 1);
        }
        return;
    }
    for (int i = 0; i < nc; i++) {
        b[i] = expr(B[i]);
        if (!possible[i][b[i]])
            return;
    }
    ++second;
    for (int i = 0; i < nres; i++)
        if (expr(E[i]))
            return;
    for (int i = 0; i < nc; i++)
        base[i] = expr(C[i]);
    loopV(0);
}
int main() {
    while (scanf("%d", &nc) == 1) {
        nu = get();
        nv = get();
        nres = get();
        if (nc > X || nu > U || nv > V || nres > 20)
            return 2;
        for (int i = 0; i < nc; i++) {
            x[i] = get();
            n[i] = get();
            a[i] = get();
        }
        for (int j = 0; j < nu; j++)
            ixU[j] = get();
        for (int j = 0; j < nv; j++)
            ixV[j] = get();
        for (int i = 0; i < nc; i++)
            for (int k = 0; k <= nu; k++)
                B[i][k] = get();
        for (int i = 0; i < nc; i++)
            for (int k = 0; k <= nu; k++)
                C[i][k] = get();
        for (int i = 0; i < nc; i++)
            for (int k = 0; k < nv; k++)
                D[i][k] = get();
        for (int i = 0; i < nres; i++)
            for (int k = 0; k <= nu; k++)
                E[i][k] = get();
        memset(values, 0, sizeof(values));
        memset(possible, 0, sizeof(possible));
        memset(bs, 0, sizeof(bs));
        for (int i = 0; i < nc; i++)
            for (int m = 1; m < 8192; m++) {
                if (__builtin_popcount((unsigned)m) != n[i])
                    continue;
                int e[4]{1, 0, 0, 0};
                for (int s = m; s; s &= s - 1) {
                    int y = __builtin_ctz(s);
                    for (int j = 3; j > 0; j--)
                        e[j] = mod(e[j] - y * e[j - 1]);
                }
                if (e[1] != a[i])
                    continue;
                values[i][e[2]][e[3]] = m;
                possible[i][e[2]] |= 1 << e[3];
                bs[i] |= 1 << e[2];
            }
        loopU(0);
    }
    printf("second %llu third %llu", (unsigned long long)second, (unsigned long long)third);
    for (int j = 0; j < 15; j++)
        if (success[j])
            printf(" cap%d %llu", j, (unsigned long long)success[j]);
    puts("");
}
