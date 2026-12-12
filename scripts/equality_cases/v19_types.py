#!/usr/bin/env python3
"""Vertex-type patterns of the width-2 reduced model in the symmetric gauge.

Symmetric gauge: every bond carries the weight mu = (1, 2, 1) and every vertex the tensor
t(c, phi; d, phi') = w(c, phi; d, phi') / (mu[d] mu[phi']), legs (bottom, left; top, right).
Type N uses t as it is, type H uses t with left and right exchanged.

1. Exact (rational) check of the symmetries of t: complement, diagonal exchange and rotation by
   180 degrees.  Hence flipping a vertex vertically gives the same tensor as flipping it
   horizontally, and there are exactly two vertex types.
2. Row matrices of the patterns c (all N), h (rows alternate), column stripes and checkerboard for
   L = 4, 6: growth rates per row, to compare with v19_patterns.py.
3. All 2^24 patterns on the torus with 4 columns and 6 rows: the maximum must be the checkerboard
   (chessboard estimate from the two bond reflections); the minimum is reported.

Usage: python3 v19_types.py
"""
import itertools
from fractions import Fraction as F
import numpy as np

W = {(0, 0, 0): F(1), (0, 1, 0): F(2), (0, 1, 1): F(2), (0, 2, 0): F(2), (0, 2, 1): F(6), (0, 2, 2): F(2),
     (1, 0, 0): F(2), (1, 0, 1): F(2), (1, 1, 0): F(3, 2), (1, 1, 1): F(4), (1, 1, 2): F(3, 2),
     (1, 2, 1): F(2), (1, 2, 2): F(2), (2, 0, 0): F(2), (2, 0, 1): F(6), (2, 0, 2): F(2),
     (2, 1, 1): F(2), (2, 1, 2): F(2), (2, 2, 2): F(1)}
MU = (1, 2, 1)


def t(c, p, d, q):
    if c + p != d + q or not 0 <= q <= 2:
        return F(0)
    return W.get((c, p, d), F(0)) / (MU[d] * MU[q])


R3 = range(3)
quad = list(itertools.product(R3, repeat=4))
print("complement      :", all(t(c, p, d, q) == t(2 - c, 2 - p, 2 - d, 2 - q) for c, p, d, q in quad))
print("diagonal        :", all(t(c, p, d, q) == t(p, c, q, d) for c, p, d, q in quad))
print("rotation by 180 :", all(t(c, p, d, q) == t(d, q, c, p) for c, p, d, q in quad))
print("horizontal flip :", all(t(c, p, d, q) == t(c, q, d, p) for c, p, d, q in quad), "(False: N and H differ)")

# kernels of the reflection in the main diagonal through a vertex: legs (bottom, right) against (left, top)
pairs = list(itertools.product(R3, repeat=2))
MN = np.array([[float(t(c, 2 - c2, 2 - q2, q)) for (c2, q2) in pairs] for (c, q) in pairs])   # type N, with complement
MH = np.array([[float(t(c, q, q2, c2)) for (c2, q2) in pairs] for (c, q) in pairs])           # type H, no complement
MHc = np.array([[float(t(c, q, 2 - q2, 2 - c2)) for (c2, q2) in pairs] for (c, q) in pairs])  # type H, with complement
for name, K in (("N, complement", MN), ("H, plain", MH), ("H, complement", MHc)):
    print(f"diagonal kernel {name:14s}: symmetric {np.allclose(K, K.T)}, eigenvalues min {np.linalg.eigvalsh((K + K.T) / 2).min():+.4f}")

# numerical tensors with sqrt(mu) absorbed on every leg; index order (bottom, left, top, right)
s = np.sqrt(np.array(MU, float))
TN = np.array([[[[float(t(c, p, d, q)) * s[c] * s[p] * s[d] * s[q] for q in R3] for d in R3] for p in R3] for c in R3])
TH = TN.transpose(0, 3, 2, 1)


def row(pattern):
    """Row matrix M[bottom word, top word] of a row of vertex types (0 = N, 1 = H), periodic."""
    L = len(pattern)
    A = None  # A[l0, r, bottoms..., tops...]
    for y, ty in enumerate(pattern):
        T = (TN, TH)[ty].transpose(1, 3, 0, 2)  # (left, right, bottom, top)
        if A is None:
            A = T.reshape(3, 3, 3, 3)
        else:
            A = np.einsum('lmBT,mrbt->lrBbTt', A, T).reshape(3, 3, 3 ** (y + 1), 3 ** (y + 1))
    return np.einsum('llBT->BT', A)


def rate(*mats):
    P = mats[0]
    for m in mats[1:]:
        P = P @ m
    return np.log(max(abs(np.linalg.eigvals(P)))) / len(mats)


print("\nlog growth rate per row")
for L in (4, 6):
    c = row([0] * L); h = row([1] * L)
    a = row([0, 1] * (L // 2)); b = row([1, 0] * (L // 2))
    rc, rh, rs, rk = rate(c), rate(c, h), rate(a), rate(a, b)
    print(f"L={L}: c={rc:.10f} h={rh:.10f} colstripe={rs:.10f} check={rk:.10f} | h-c={rh - rc:.3e} check-h={rk - rh:.3e}")

# exhaustive search on 4 columns x 6 rows
Lc = 4
rows = [row(p) for p in itertools.product((0, 1), repeat=Lc)]
n = len(rows)
trip = np.array([rows[i] @ rows[j] @ rows[k] for i in range(n) for j in range(n) for k in range(n)])
m = trip.shape[0]
G = trip.reshape(m, -1) @ trip.transpose(0, 2, 1).reshape(m, -1).T  # G[I, J] = tr(P_I P_J)
logZ = np.log(G)


def decode(I, J):
    pat = []
    for X in (I, J):
        for r in (X // (n * n), (X // n) % n, X % n):
            pat.append(''.join('NH'[(r >> (Lc - 1 - y)) & 1] for y in range(Lc)))
    return pat


zc = logZ[0, 0]
imax = np.unravel_index(np.argmax(logZ), logZ.shape); imin = np.unravel_index(np.argmin(logZ), logZ.shape)
print(f"\n4 x 6 torus, {m * m} patterns")
print(f"uniform       log Z = {zc:.12f}")
print(f"maximum       log Z = {logZ[imax]:.12f}  rows {decode(*imax)}")
print(f"minimum       log Z = {logZ[imin]:.12f}  rows {decode(*imin)}")
print(f"patterns below the uniform one by more than 1e-9: {int((logZ < zc - 1e-9).sum())}")
# flat patterns: type(y, z) = a(y) xor b(z), i.e. every row and every column has one direction
top = np.argwhere(logZ >= zc - 1e-9)
flat = 0
for I, J in top:
    p = decode(I, J)
    flat += all(r == p[0] or all(x != y for x, y in zip(r, p[0])) for r in p)
print(f"patterns not below the uniform one: {len(top)}, of which flat: {flat} (flat patterns in total: {2 ** (Lc + 6 - 1)})")
hI = (0 * n + (n - 1)) * n + 0  # rows N, H, N
hJ = ((n - 1) * n + 0) * n + (n - 1)
print(f"row stripes   log Z = {logZ[hI, hJ]:.12f}")
a, b = int('0101', 2), int('1010', 2)
print(f"column stripes log Z = {logZ[(a * n + a) * n + a, (a * n + a) * n + a]:.12f}")
print(f"checkerboard  log Z = {logZ[(a * n + b) * n + a, (b * n + a) * n + b]:.12f}")
