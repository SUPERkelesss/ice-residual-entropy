"""Derive the 19 vertex weights of the reduced width-2 model and check its symmetries exactly.

Row y of the width-2 torus has U-cells (0,y),(1,y) and V-cells (0,y),(1,y); V(x,y) ~ U(x,y), U(x+1,y),
U(x+1,y+1).  c, d = numbers of selected lower / upper vertical bonds of the row, phi = number of selected
edges from V-row y-1 to U-row y (phi') = from V-row y to U-row y+1.  The weight w(c,phi;d,phi') is the
number of fillings of the row, averaged over the arrangements of the c lower bonds and summed over the
arrangements of the d upper bonds and of phi'.  Checks, all in exact rational arithmetic:
  * c + phi = d + phi' on the support (19 vertices);
  * w is invariant under 0 <-> 2 on all four bonds, and under exchanging (c,d) with (phi,phi');
  * the kernel M[(c,phi'),(c~,phi~')] = w(c, 2-c~; 2-phi~', phi') is symmetric positive definite.
The last property is reflection positivity of the cubic-type model for the reflection in a diagonal of
the (y,z) lattice composed with 0 <-> 2.
"""
import itertools
from fractions import Fraction

full = {}
for x00, x01, x10, x11, f0, f1, e0, e1 in itertools.product((0, 1), repeat=8):
    a0, a1 = 2 - (f1 + x00 + x10), 2 - (f0 + x01 + x11)
    b0, b1 = 2 - (x00 + x01 + e0), 2 - (x10 + x11 + e1)
    if all(v in (0, 1) for v in (a0, a1, b0, b1)):
        key = (a0, a1, b0, b1, (f0, f1), (e0, e1))
        full[key] = full.get(key, 0) + 1
arr = {0: [(0, 0)], 1: [(1, 0), (0, 1)], 2: [(1, 1)]}
w = {}
for c, p, d, q in itertools.product(range(3), repeat=4):
    vals = set()
    for f in arr[p]:
        tot = Fraction(0)
        for a in arr[c]:
            for b in arr[d]:
                for e in arr[q]:
                    tot += full.get((a[0], a[1], b[0], b[1], f, e), 0)
        vals.add(tot / len(arr[c]))
    assert len(vals) == 1, "weight depends on the representative of the incoming bond class"
    w[c, p, d, q] = vals.pop()
support = sorted(k for k, v in w.items() if v)
print(len(support), "vertices")
for c, p, d, q in support:
    print(f"  w(c={c}, phi={p}; d={d}, phi'={q}) = {w[c, p, d, q]}")
assert all(c + p == d + q for c, p, d, q in support)
assert all(w[c, p, d, q] == w[2 - c, 2 - p, 2 - d, 2 - q] for c, p, d, q in w)
assert all(w[c, p, d, q] == w[p, c, q, d] for c, p, d, q in w)
print("conservation, 0<->2 symmetry and diagonal symmetry hold")
states = [(c, q) for c in range(3) for q in range(3)]
M = [[w[c, 2 - c2, 2 - q2, q] for (c2, q2) in states] for (c, q) in states]
assert all(M[i][j] == M[j][i] for i in range(9) for j in range(9))


def det(A):
    A = [row[:] for row in A]
    n, dval = len(A), Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            dval = -dval
        dval *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            A[r] = [x - f * y for x, y in zip(A[r], A[i])]
    return dval


minors = [det([row[:k] for row in M[:k]]) for k in range(1, 10)]
print("leading principal minors of the diagonal-reflection kernel:", [str(m) for m in minors])
assert all(m > 0 for m in minors)
print("the kernel is positive definite")
