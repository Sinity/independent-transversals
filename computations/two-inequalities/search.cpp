// Searches for small values of an inequality of the paper on small systems, in floating point.
//
//   g++ -O2 -std=c++17 -o search search.cpp
//   ./search WHAT n k low high seconds seed
//
// WHAT = sharp    the left side of (6.7) divided by the sum of s_r^2 Z_r
//        second   1 minus the sum of 1/Z_r, without free labels (low and high are not used)
//        sum      1 minus the sum of Z_r divided by n^2 Z / 2, without free labels
// n rows (at most 7) with k labels (at most 6); free labels with masses between low and high.
// Conflicts have strengths between 0 and 1, see systems.py. The program starts from a ring that is
// slightly changed, or from a random system, and makes random changes, first also some that raise
// the value (simulated annealing). It prints the least value found and the system.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

const int N = 7, K = 6;
int n, k;
std::string what;
double low, high;
std::mt19937_64 generator;

double uniform() { return std::uniform_real_distribution<double>(0, 1)(generator); }
int below(int m) { return int(generator() % m); }

struct System {
    double mass[N][K], c[N][K][N][K], z[N];

    double load(int i, int a) const {
        double s = 0;
        for (int j = 0; j < n; j++)
            for (int b = 0; b < k; b++) s += mass[j][b] * c[i][a][j][b];
        return s;
    }

    void set(int i, int a, int j, int b, double v) {
        if (i != j) c[i][a][j][b] = c[j][b][i][a] = std::min(1., std::max(0., v));
    }

    // Rows get mass 2; strengths are lowered until every load is at most 1.
    void repair() {
        for (int i = 0; i < n; i++) {
            double s = 0;
            for (int a = 0; a < k; a++) s += mass[i][a] = std::max(mass[i][a], 1e-9);
            for (int a = 0; a < k; a++) mass[i][a] *= 2 / s;
        }
        for (int i = 0; i < n; i++)
            for (int a = 0; a < k; a++) {
                double l = load(i, a);
                if (l <= 1) continue;
                for (int j = 0; j < n; j++)
                    for (int b = 0; b < k; b++) set(i, a, j, b, c[i][a][j][b] / l);
            }
    }
};

// Adds the weights of all choices in the rows from i on to count, and of those in which row r has
// its free label, divided by z_r, to part[r].
void choices(const System &s, int i, double weight, int *label, double &count, double *part) {
    if (i == n) {
        count += weight;
        for (int r = 0; r < n; r++)
            if (label[r] < 0) part[r] += weight / s.z[r];
        return;
    }
    label[i] = -1;
    choices(s, i + 1, weight * s.z[i], label, count, part);
    for (int a = 0; a < k; a++) {
        double w = weight * s.mass[i][a];
        for (int j = 0; j < i && w > 0; j++)
            if (label[j] >= 0) w *= 1 - s.c[i][a][j][label[j]];
        if (w <= 0) continue;
        label[i] = a;
        choices(s, i + 1, w, label, count, part);
    }
    label[i] = -1;
}

// The count without free labels, for the rows other than skip.
double plain(const System &s, int i, int skip, double weight, int *label) {
    if (i == n) return weight;
    label[i] = -1;
    if (i == skip) return plain(s, i + 1, skip, weight, label);
    double total = 0;
    for (int a = 0; a < k; a++) {
        double w = weight * s.mass[i][a];
        for (int j = 0; j < i && w > 0; j++)
            if (label[j] >= 0) w *= 1 - s.c[i][a][j][label[j]];
        if (w <= 0) continue;
        label[i] = a;
        total += plain(s, i + 1, skip, w, label);
    }
    label[i] = -1;
    return total;
}

double value(const System &s) {
    int label[N];
    double part[N] = {0}, count = 0, sum = 0;
    if (what == "sharp") {
        choices(s, 0, 1, label, count, part);
        double scale = 0;
        for (int r = 0; r < n; r++) {
            double square = s.z[r] * s.z[r] + 4 * s.z[r];
            sum += (count * count - square * part[r] * part[r] - 4) / part[r];
            scale += square * part[r];
        }
        return sum / scale;
    }
    for (int r = 0; r < n; r++) part[r] = plain(s, 0, r, 1, label);
    if (what == "second") {
        for (int r = 0; r < n; r++) sum += 1 / part[r];
        return 1 - sum;
    }
    count = plain(s, 0, -1, 1, label);
    for (int r = 0; r < n; r++) sum += part[r];
    return 1 - sum / (.5 * n * n * count);
}

double random_free() { return std::exp(std::log(low) + uniform() * std::log(high / low)); }

System start() {
    System s = {};
    for (int i = 0; i < n; i++) s.z[i] = random_free();
    int kind = below(3);
    for (int i = 0; i < n; i++)
        for (int a = 0; a < k; a++) s.mass[i][a] = kind ? .2 + uniform() : 1;
    if (kind == 0) {
        for (int i = 0; i < n; i++)  // a label belongs to the first half if a < k / 2
            for (int a = 0; a < k; a++) s.mass[i][a] = a < k / 2 ? 1. / (k / 2) : 1. / (k - k / 2);
        for (int i = 0; i < n && n > 2; i++)
            for (int a = 0; a < k / 2; a++)
                for (int b = k / 2; b < k; b++) s.set(i, a, (i + 1) % n, b, 1);
        for (int t = 0; t < 3; t++) s.set(below(n), below(k), below(n), below(k), uniform());
    } else {
        double density = uniform();
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                for (int a = 0; a < k; a++)
                    for (int b = 0; b < k; b++)
                        if (uniform() < density) s.set(i, a, j, b, kind == 1 ? 1 : uniform());
    }
    s.repair();
    return s;
}

void change(System &s) {
    double step = std::pow(10, -3 * uniform());
    int kind = below(10);
    if (kind < 5) {  // some strengths
        for (int t = 1 + below(3); t > 0; t--) {
            int i = below(n), j = below(n), a = below(k), b = below(k), type = below(4);
            double old = s.c[i][a][j][b];
            s.set(i, a, j, b, type == 0 ? 0 : type == 1 ? 1 : old + step * (2 * uniform() - 1));
        }
    } else if (kind < 7) {  // a mass
        s.mass[below(n)][below(k)] *= std::exp(step * (2 * uniform() - 1));
    } else if (kind < 9) {  // a free label
        double &z = s.z[below(n)];
        z = std::min(high, std::max(low, z * std::exp(step * (2 * uniform() - 1))));
    } else {  // move strength from the pairs pq and rt to the pairs pr and qt
        int i = below(n), j = below(n), l = below(n), m = below(n);
        int p = below(k), q = below(k), r = below(k), t = below(k);
        if (i == j || l == m || i == l || j == m) return;
        double d = uniform() * std::min({s.c[i][p][j][q], s.c[l][r][m][t],
                                         1 - s.c[i][p][l][r], 1 - s.c[j][q][m][t]});
        s.set(i, p, j, q, s.c[i][p][j][q] - d);
        s.set(l, r, m, t, s.c[l][r][m][t] - d);
        s.set(i, p, l, r, s.c[i][p][l][r] + d);
        s.set(j, q, m, t, s.c[j][q][m][t] + d);
    }
    s.repair();
}

int main(int argc, char **argv) {
    if (argc != 8) {
        std::puts("usage: search sharp|second|sum n k low high seconds seed");
        return 1;
    }
    what = argv[1], n = std::atoi(argv[2]), k = std::atoi(argv[3]);
    low = std::atof(argv[4]), high = std::atof(argv[5]);
    double seconds = std::atof(argv[6]);
    generator.seed(std::atoi(argv[7]));
    if (n < 2 || n > N || k < 2 || k > K || !(0 < low && low < high) ||
        (what != "sharp" && what != "second" && what != "sum")) {
        std::puts("wrong arguments");
        return 1;
    }
    auto begin = std::chrono::steady_clock::now();
    auto time = [&] {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
    };
    System best = start();
    double least = value(best);
    int runs = 0, steps = n <= 4 ? 4000 : n == 5 ? 1500 : 600;
    for (; time() < seconds; runs++) {
        System s = start();
        double now = value(s);
        for (int t = 0; t < steps && time() < seconds; t++) {
            System next = s;
            change(next);
            double v = value(next), heat = .02 * std::pow(1e-4, double(t) / steps);
            if (v <= now || uniform() < std::exp((now - v) / heat)) s = next, now = v;
            if (now < least) least = now, best = s;
        }
    }
    std::printf("%s, %d rows, %d labels, %d runs: least value %.4g\n", argv[1], n, k, runs, least);
    for (int i = 0; i < n; i++) {
        std::printf("  row %d: free %.4g, masses", i, best.z[i]);
        for (int a = 0; a < k; a++) std::printf(" %.4f", best.mass[i][a]);
        std::puts("");
    }
    for (int i = 0; i < n; i++)
        for (int a = 0; a < k; a++)
            for (int j = i + 1; j < n; j++)
                for (int b = 0; b < k; b++)
                    if (best.c[i][a][j][b] > 1e-6)
                        std::printf("  %d.%d - %d.%d: %.4f\n", i, a, j, b, best.c[i][a][j][b]);
}
