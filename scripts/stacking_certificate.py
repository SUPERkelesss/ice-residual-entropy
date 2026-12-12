"""Exact three-trace bulk certificate for rectangular sections, section 10.

Run: python3 scripts/stacking_certificate.py 3 3 2
Uses NumPy object arrays. Time and memory are exponential in a*b.
"""
import argparse
from fractions import Fraction

import numpy as np

from normality_moments import blocks, show


def counts(a, b, m):
    if min(a, b) < 3 or m < 2 or m & (m-1):
        raise ValueError("require a,b >= 3 and dyadic m >= 2")
    # blocks uses e1 and e1+e2 as offsets. In that basis the desired
    # rectangular periods (a,0), (0,b) map to (a,0), (b,b).
    z, half, w = 0, 0, 0
    for k, inv, mult in blocks(a, b, b % a):
        p = k @ k.T
        for _ in range(m.bit_length()-1):
            p = p @ p
        # p = A^m. Inversion conjugates A to B. Complementation
        # accounts for the reflected flux sector when mult is two.
        z += mult * int(np.sum(p*p))
        half += mult * int(np.trace(p))
        w += mult * int(np.sum(p*p[np.ix_(inv, inv)]))
    if not 0 < w <= z <= half**2:
        raise ArithmeticError("trace consistency check failed")
    return z, half, w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("a", "b", "m"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    a, b, m = args.a, args.b, args.m
    z, half, w = counts(a, b, m)
    penalty = 16*m*(a+b)
    left = z*z
    right = (half*half*w) << penalty
    print("Z_m =", z, "\nZ_(m/2) =", half, "\nW_m =", w)
    print("boundary penalty in bits:", penalty)
    print("finite log margin per slot (rounded):",
          show(Fraction(left, half*half*w), a*b))
    if left > right:
        print("STRICT BULK CERTIFICATE. Log gap lower bound (rounded):",
              show(Fraction(left, right), 8*m*a*b))
    else:
        print("INCONCLUSIVE. This is not an equality certificate.")


if __name__ == "__main__":
    main()
