"""List the sublattices of index N of the triangular lattice up to its 12 point symmetries.

Coordinates (x, y) refer to e1, e2 with |e1| = |e2| = |e1 + e2| = 1, so |(x, y)|^2 = x^2 + y^2 - x y.
A sublattice is given in the normal form (n1, 0), (k, n2) used by torus_gap.cpp.
Usage: python3 tori.py N [min_norm2]   -> lines "n1 n2 k   shortest norm^2   reduced Gram"
"""
import sys
from math import gcd


def egcd(a, b):
    if b == 0:
        return (abs(a), (1 if a >= 0 else -1), 0)
    g, s, t = egcd(b, a % b)
    return g, t, s - (a // b) * t


def normal_form(v1, v2):
    (a, b), (c, d) = v1, v2
    det = abs(a * d - b * c)
    g, s, t = egcd(b, d)
    n2 = g
    n1 = det // n2
    k = (s * a + t * c) % n1
    return (n1, n2, k)


ROT = lambda v: (v[0] - v[1], v[0])      # rotation by 60 degrees
MIR = lambda v: (v[1], v[0])             # a mirror
norm2 = lambda v: v[0] * v[0] + v[1] * v[1] - v[0] * v[1]


def canonical(n1, n2, k):
    best = None
    for mir in (False, True):
        v1, v2 = (n1, 0), (k, n2)
        if mir:
            v1, v2 = MIR(v1), MIR(v2)
        for _ in range(6):
            v1, v2 = ROT(v1), ROT(v2)
            nf = normal_form(v1, v2)
            best = nf if best is None or nf < best else best
    return best


def shape(n1, n2, k):
    pts = sorted(((norm2((i * n1 + j * k, j * n2)), (i * n1 + j * k, j * n2))
                  for i in range(-8, 9) for j in range(-8, 9) if (i, j) != (0, 0)))
    a = pts[0][1]
    b = next(p for _, p in pts if p[0] * a[1] - p[1] * a[0] != 0)
    dot = a[0] * b[0] + a[1] * b[1] - (a[0] * b[1] + a[1] * b[0]) / 2
    return norm2(a), norm2(b), abs(dot)


if __name__ == "__main__":
    N = int(sys.argv[1])
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    seen = {}
    for n1 in range(1, N + 1):
        if N % n1:
            continue
        for k in range(n1):
            c = canonical(n1, N // n1, k)
            seen.setdefault(c, shape(*c))
    for c, sh in sorted(seen.items(), key=lambda kv: (-kv[1][0], -kv[1][1])):
        if sh[0] >= lo:
            print(*c, " ", sh[0], sh[1], sh[2])
