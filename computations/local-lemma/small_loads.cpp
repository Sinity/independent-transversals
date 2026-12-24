// Question 2 of Section 9: is P(no conflict) >= (c_k/k)^n for every system whose loads are at most 1/k, k > 2?
// Local search for a counterexample. n variables with m values each, integer weights of sum D, any conflicts.
// k = D / (largest load); only systems with 7/3 <= k <= 3 are compared. P is counted exactly, the bound is floating point.
// g++ -O2 -std=c++17 small_loads.cpp -o small_loads;  ./small_loads n m D steps seed
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
int n, m, D;
struct System { int w[8][8]; bool e[64][64]; };
System s;
long long count_free(int i, unsigned long long blocked) {
    if (i == n) return 1;
    long long t = 0;
    for (int a = 0; a < m; a++) {
        int v = i*m + a;
        if (!s.w[i][a] || (blocked >> v & 1)) continue;
        unsigned long long b = blocked;
        for (int u = (i+1)*m; u < n*m; u++) if (s.e[v][u]) b |= 1ULL << u;
        t += s.w[i][a]*count_free(i+1, b);
    }
    return t;
}
int largest_load() {
    int best = 0;
    for (int v = 0; v < n*m; v++) if (s.w[v/m][v%m]) {
        int t = 0;
        for (int u = 0; u < n*m; u++) if (s.e[v][u]) t += s.w[u/m][u%m];
        best = max(best, t);
    }
    return best;
}
// (P^(1/n)) / (c_k/k); below 1 would be a counterexample. Returns 9 outside the range of k.
double quotient() {
    int load = largest_load();
    if (3*load < D || 7*load > 3*D) return 9;
    double k = double(D)/load, lc = (k-1)*log(k-1) - (k-2)/2*log(k*(k-2)) - log(k);
    long long c = count_free(0, 0);
    return c ? exp(log(double(c))/n - log(double(D)) - lc) : 0;
}
int main(int argc, char** argv) {
    if (argc < 6) return 1;
    n = atoi(argv[1]); m = atoi(argv[2]); D = atoi(argv[3]);
    long steps = atol(argv[4]); mt19937 r(atoi(argv[5]));
    if (n < 2 || n > 8 || m < 2 || n*m > 48 || D < m) return 1;
    double least = 9; long compared = 0;
    for (long start = 0; start < 20; start++) {
        s = System();
        for (int i = 0; i < n; i++) { for (int a = 0; a < m; a++) s.w[i][a] = 1; for (int q = m; q < D; q++) s.w[i][r()%m]++; }
        double now = 9;
        for (long t = 0; t < steps; t++) {
            System old = s;
            for (int c = 1 + r()%3; c--;) {
                if (r()%4) { int v = r()%(n*m), u = r()%(n*m); if (v/m != u/m) s.e[v][u] = s.e[u][v] = !s.e[v][u]; }
                else { int i = r()%n, a = r()%m, b = r()%m; if (s.w[i][a] > 1) { s.w[i][a]--; s.w[i][b]++; } }
            }
            double q = quotient();
            bool inside = q < 9; compared += inside;
            double heat = 0.01*(1 - double(t)/steps) + 1e-9;
            // before the range is reached, accept every step that keeps the largest load at most 3D/7
            bool take = inside ? (q <= now || uniform_real_distribution<>(0, 1)(r) < exp((now-q)/heat))
                               : (now == 9 && 7*largest_load() <= 3*D);
            if (take) { now = q; } else s = old;
            if (inside && q < least) least = q;
        }
    }
    printf("n=%d m=%d D=%d: %ld systems compared, least quotient %.6f%s\n", n, m, D, compared, least, least < 1-1e-9 ? "  COUNTEREXAMPLE" : "");
}
