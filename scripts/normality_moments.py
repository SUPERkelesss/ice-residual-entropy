"""Finite-thickness diagnostic from paper/stacking-rigidity.md, sections 9 and 10.

Python 3.10+, numpy. Optional gmpy2 speeds up the 10-site case.
Run without arguments for a quick test, add --ten for the larger torus.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
import sys

import numpy as np

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


def blocks(a, b, twist):
    # Cylinder convention of RESEARCH.md, D={(0,0),(1,0),(1,1)}.
    n = a*b

    def cell(x, y):
        wraps, y = divmod(y, b)
        return ((x - wraps*twist) % a)*b + y

    adj = [(cell(x,y), cell(x+1,y), cell(x+1,y+1))
           for x in range(a) for y in range(b)]
    inverse = [cell(-x, -y) for x in range(a) for y in range(b)]
    for flux in range(n//2+1):
        masks = [sum(1 << i for i in s) for s in combinations(range(n), flux)]
        idx = {v: i for i, v in enumerate(masks)}
        inv = [idx[sum(1 << inverse[i] for i in range(n) if v >> i & 1)]
               for v in masks]
        mat = np.zeros((len(masks), len(masks)), dtype=object)
        degree = [0]*n
        left = [3]*n

        def visit(j, top, col):
            if j == n:
                bottom = sum((2-d) << i for i, d in enumerate(degree))
                mat[idx[bottom], col] += 1
                return
            sites = adj[j]
            for v in sites:
                left[v] -= 1
            for special in sites:
                used = (special,) if top >> j & 1 else [x for x in sites if x != special]
                for v in used:
                    degree[v] += 1
                if all(degree[v] <= 2 and degree[v]+left[v] >= 1 for v in sites):
                    visit(j+1, top, col)
                for v in used:
                    degree[v] -= 1
            for v in sites:
                left[v] += 1

        for col, top in enumerate(masks):
            visit(0, top, col)
        if not np.array_equal(mat.T, mat[np.ix_(inv, inv)]):
            raise ValueError("inversion mismatch")
        yield np.vectorize(mpz, otypes=[object])(mat), inv, (1 if 2*flux == n else 2)


def bound(mat):
    # For nonnegative A, any positive x gives min Ax/x <= rho <= max Ax/x.
    x = np.full(mat.shape[0], mpz(1), dtype=object)
    for _ in range(20):
        x = mat @ x
    ratios = [Fraction(int(t), int(s)) for t, s in zip(mat @ x, x)]
    return min(ratios), max(ratios)


def show(ratio, n):
    with localcontext() as ctx:
        ctx.prec = 36
        return str((ctx.ln(Decimal(ratio.numerator)/Decimal(ratio.denominator))/n)
                   .quantize(Decimal('1e-11')))


def study(shape, levels):
    n = shape[0]*shape[1]
    pure, mixed = [0]*levels, [0]*levels
    lo = hi = Fraction(0)
    invariant = True
    for k, inv, multiplicity in blocks(*shape):
        # If K preserves inversion-even vectors on a generating subspace,
        # then its iterates on the all-ones vector stay inversion-even.
        v = np.ones(len(inv), dtype=object)
        if n == 6:
            for _ in range(len(inv)):
                v = k @ v
                invariant &= np.array_equal(v, v[inv])
        power = k @ k.T
        l, h = bound(power)
        lo, hi = max(lo, l), max(hi, h)
        for j in range(levels):
            pure[j] += multiplicity*int(np.sum(power*power))
            mixed[j] += multiplicity*int(np.sum(power*power[np.ix_(inv, inv)]))
            if j+1 < levels:
                power = power @ power
    print(shape, "Z_A, Z_AB =", pure[0], mixed[0], flush=True)
    if n == 6:
        if not invariant or not pure[0] > mixed[0]:
            raise ValueError("equal-cylinder control failed")
        print("K^j 1 inversion invariant through each block dimension")
    print(" m   D       E interval       D-E interval      exact sign of D-E")
    for j, (z, w) in enumerate(zip(pure, mixed)):
        m = 2**j
        low, high = lo**(2*m), hi**(2*m)
        sign = '+' if low > w else '-' if high < w else '?'
        if n == 6 and sign == '+':
            raise ValueError("false positive")
        print(m, *(show(t, n) for t in (Fraction(z,w), z/high, z/low, low/w, high/w)),
              sign, flush=True)
    # The three-trace test at m=2k compares Z_m^2 with Z_k^2 W_m,
    # Z_k=tr A^(2k), W_k=tr A^k B^k. Also bound the next test without
    # squaring the largest matrix: W_(2k) <= lambda^(2k) W_k, lambda=||A||.
    for j in range(1, levels):
        left = pure[j]**2
        right = pure[j-1]**2 * mixed[j]
        print("three traces, m =", 2**j, "margin", show(Fraction(left,right),n),
              "sign", '+' if left > right else '-' if left < right else '0')
        if n == 6 and left > right:
            raise ValueError("false positive in the three-trace test")
    k_last = 2**(levels-1)
    lower = lo**(8*k_last) / (pure[-1]**2 * hi**(2*k_last) * mixed[-1])
    print("three traces, m =", 2*k_last, "log margin lower bound (rounded)",
          show(lower,n), "certified positive:", lower > 1, flush=True)
    if shape == (5,2,3) and levels == 6 and lower <= 1:
        raise ValueError("ten-site certificate failed")


if __name__ == '__main__':
    study((2,3,0), 5)
    study((3,3,0), 4)
    if '--ten' in sys.argv:
        study((5,2,3), 6)
