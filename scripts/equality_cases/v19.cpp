// Row transfer of the 19-vertex model obtained from the width-2 ice torus (periods (2,0), (0,L)).
// State on each vertical bond c in {0,1,2}, on each horizontal bond phi in {0,1,2}; c + phi_in = d + phi_out.
// B(c,d) = sum over phi_0 of prod_y w(c_y, phi_{y-1}; d_y, phi_y) on the ring of length L.
// apply(x, y): y(c) = sum_d B(c,d) x(d), vectors indexed by base-3 words (digit y = letter at row y);
// only words with digit sum L are used.
// Build: g++ -O3 -march=native -fopenmp -shared -fPIC -o libv19.so v19.cpp
#include <cstdint>
#include <vector>
#include <omp.h>
static int L;
static long P3[24];
static std::vector<int8_t> ds;      // digit sums
static std::vector<double> buf;     // 3^L * 3 (phi_0)
static const double W[3][3][3] = {  // W[c][phi_in][d], phi_out = c + phi_in - d
  {{1, 0, 0}, {2, 2, 0}, {2, 6, 2}},
  {{2, 2, 0}, {1.5, 4, 1.5}, {0, 2, 2}},
  {{2, 6, 2}, {0, 2, 2}, {0, 0, 1}}};
extern "C" {
void setup(int l) {
  L = l; P3[0] = 1; for (int i = 1; i <= L; i++) P3[i] = 3 * P3[i - 1];
  ds.assign(P3[L], 0); for (long i = 1; i < P3[L]; i++) ds[i] = ds[i / 3] + i % 3;
  buf.assign(3 * P3[L], 0.0);
}
void apply(const double* x, double* out) {
  long n = P3[L];
  #pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) { double v = (ds[i] == L) ? x[i] : 0.0; buf[3 * i] = buf[3 * i + 1] = buf[3 * i + 2] = v; }
  for (int y = 0; y < L; y++) {
    long s = P3[y], hiN = P3[L - 1 - y];
    #pragma omp parallel for schedule(static)
    for (long hi = 0; hi < hiN; hi++)
      for (long lo = 0; lo < s; lo++) {
        long base = hi * 3 * s + lo; int rest = ds[base];
        for (int p0 = 0; p0 < 3; p0++) {
          double old[3] = {buf[3 * base + p0], buf[3 * (base + s) + p0], buf[3 * (base + 2 * s) + p0]}, nw[3] = {0, 0, 0};
          for (int d = 0; d < 3; d++) {
            if (old[d] == 0.0) continue;
            int pin = p0 + rest + d - L; if (pin < 0 || pin > 2) continue;
            for (int c = 0; c < 3; c++) { int pout = pin + c - d; if (pout < 0 || pout > 2) continue; nw[c] += W[c][pin][d] * old[d]; }
          }
          buf[3 * base + p0] = nw[0]; buf[3 * (base + s) + p0] = nw[1]; buf[3 * (base + 2 * s) + p0] = nw[2];
        }
      }
  }
  #pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) out[i] = (ds[i] == L) ? buf[3 * i] + buf[3 * i + 1] + buf[3 * i + 2] : 0.0;
}
}
