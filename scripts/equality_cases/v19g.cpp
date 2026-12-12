// Row transfer of the reduced width-2 model with a type per column: eps[y] = +1 (lines move to larger y)
// or -1 (lines move to smaller y).  For eps = +1: phi_right = phi_left + c - d, weight W[c][phi_left][d];
// for eps = -1: phi_left = phi_right + c - d, weight W[c][phi_right][d].
// These are the weights in the gauge 'averaged over inputs, summed over outputs'; a horizontal bond shared by
// two columns of different type carries the extra factor mu(phi)^((eps[y+1]-eps[y])/2), mu = (1,2,1), so that
// the model is the exact image of the ice model with reflected columns.
// The conserved quantity of a row is sum_y eps[y] * c_y; vectors live on words with that sum equal to S.
// apply(x, out): out(c) = sum_d B(c,d) x(d).
// Build: g++ -O3 -march=native -fopenmp -shared -fPIC -o libv19g.so v19g.cpp
#include <cstdint>
#include <vector>
#include <omp.h>
static int L, Ssec;
static long P3[24];
static int eps[24];
static std::vector<int8_t> ds;
static std::vector<double> buf;
static const double W[3][3][3] = {
  {{1, 0, 0}, {2, 2, 0}, {2, 6, 2}},
  {{2, 2, 0}, {1.5, 4, 1.5}, {0, 2, 2}},
  {{2, 6, 2}, {0, 2, 2}, {0, 0, 1}}};
extern "C" {
void setup(int l, const int* e, int s) {
  L = l; Ssec = s; P3[0] = 1; for (int i = 1; i <= L; i++) P3[i] = 3 * P3[i - 1];
  for (int i = 0; i < L; i++) eps[i] = e[i];
  ds.assign(P3[L], 0);
  for (long i = 1; i < P3[L]; i++) { int y = 0; long t = i; while (t % 3 == 0) { t /= 3; y++; } ds[i] = ds[i - P3[y]] + eps[y]; }
  buf.assign(3 * P3[L], 0.0);
}
int sector(long i) { return ds[i] == Ssec; }
void apply(const double* x, double* out) {
  long n = P3[L];
  #pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) { double v = (ds[i] == Ssec) ? x[i] : 0.0; buf[3 * i] = buf[3 * i + 1] = buf[3 * i + 2] = v; }
  for (int y = 0; y < L; y++) {
    long s = P3[y], hiN = P3[L - 1 - y]; int e = eps[y];
    // bond between columns y and y+1: factor mu(phi)^((eps[y+1]-eps[y])/2), mu = (1,2,1)
    int de = (eps[(y + 1) % L] - e) / 2; double bf[3] = {1.0, de > 0 ? 2.0 : de < 0 ? 0.5 : 1.0, 1.0};
    #pragma omp parallel for schedule(static)
    for (long hi = 0; hi < hiN; hi++)
      for (long lo = 0; lo < s; lo++) {
        long base = hi * 3 * s + lo; int rest = ds[base];
        for (int p0 = 0; p0 < 3; p0++) {
          double old[3] = {buf[3 * base + p0], buf[3 * (base + s) + p0], buf[3 * (base + 2 * s) + p0]}, nw[3] = {0, 0, 0};
          for (int d = 0; d < 3; d++) {
            if (old[d] == 0.0) continue;
            int left = p0 + rest + e * d - Ssec; if (left < 0 || left > 2) continue;
            for (int c = 0; c < 3; c++) {
              int right = p0 + rest + e * c - Ssec; if (right < 0 || right > 2) continue;
              nw[c] += (e > 0 ? W[c][left][d] : W[c][right][d]) * bf[right] * old[d];
            }
          }
          buf[3 * base + p0] = nw[0]; buf[3 * (base + s) + p0] = nw[1]; buf[3 * (base + 2 * s) + p0] = nw[2];
        }
      }
  }
  #pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) out[i] = (ds[i] == Ssec) ? buf[3 * i] + buf[3 * i + 1] + buf[3 * i + 2] : 0.0;
}
}
