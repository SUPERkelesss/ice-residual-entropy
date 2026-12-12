"""Exact integer certificate that rho(K_m) < ||K_m||_2 on one flux block of a torus.

Usage: python3 strict_certificate.py dump.bin matrix.bin
Both files come from `torus_gap n1 n2 k m dump.bin matrix.bin`.
On translation-invariant vectors K^T acts by the integer orbit matrix T and K = P T P, P the orbit
permutation induced by inversion.  Floating point is used only to propose integer vectors u > 0 and x.
The check itself is in exact integer arithmetic:
    rho(K) = rho(T) <= max_i (T u)_i / u_i = a / b          (Collatz-Wielandt, u > 0)
    ||K||^2 >= <K x, K x>_w / <x, x>_w = c / d              (w = orbit sizes)
and the certificate is  c * b^2 > d * a^2.
"""
import sys
from fractions import Fraction
import numpy as np

with open(sys.argv[1], "rb") as fh:
    N, NO = (int(v) for v in np.fromfile(fh, dtype=np.int32, count=2))
    reps = np.fromfile(fh, dtype=np.uint64, count=NO)
    osize = [int(v) for v in np.fromfile(fh, dtype=np.int32, count=NO)]
    Rorb = [int(v) for v in np.fromfile(fh, dtype=np.int32, count=NO)]
    l = np.fromfile(fh, dtype=np.float64, count=NO)
T = np.fromfile(sys.argv[2], dtype=np.uint32).reshape(NO, NO)
Tf = T.astype(float)
# proposals
x = np.ones(NO)
Rv = np.array(Rorb)
w = np.array(osize, dtype=float)
for _ in range(5000):
    y = Tf @ (Tf @ x[Rv])[Rv]          # K^T K x
    x = y / np.abs(y).max()
SCALE = 10 ** 13
u = [max(1, int(round(v / l.min() * 1000))) if False else max(1, int(round(v / l.max() * SCALE))) for v in l]
xi = [int(round(v * SCALE)) for v in x]
Ti = [[int(v) for v in row] for row in T]
mul = lambda vec: [sum(a * b for a, b in zip(row, vec) if a) for row in Ti]
Tu = mul(u)
alpha = max(Fraction(a, b) for a, b in zip(Tu, u))
z = mul([xi[Rorb[i]] for i in range(NO)])
Kx = [z[Rorb[i]] for i in range(NO)]
c = sum(s * v * v for s, v in zip(osize, Kx))
d = sum(s * v * v for s, v in zip(osize, xi))
a, b = alpha.numerator, alpha.denominator
ok = c * b * b > d * a * a
ratio = Fraction(c * b * b, d * a * a)
print(f"N={N} orbits={NO} certificate {'HOLDS' if ok else 'FAILS'}: ||K||^2/rho^2 >= 1 + {float(ratio - 1):.3e}")
sys.exit(0 if ok else 1)
