"""Growth rates of the reduced width-2 model for the four row/column type patterns, ring length L (even).

  c      : all vertices of type N                 rate rho(B+)                 (cubic-type)
  h      : rows alternate, columns uniform        rate rho(B+ B-)^(1/2)        (hexagonal-type)
  colalt : rows uniform, columns alternate        rate rho(Ba)
  check  : rows and columns alternate             rate rho(Ba Ba')^(1/2)
B+ / B- have all columns of type +1 / -1; Ba has eps = (+,-,+,-,...) and Ba' the opposite.
Prints log-rates per row.  Floating point (ARPACK).   Usage: python3 v19_patterns.py libv19g.so L [L ...]
"""
import ctypes
import sys
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigs

lib = ctypes.CDLL(sys.argv[1])
dp = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
ip = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
lib.apply.argtypes = [dp, dp]
lib.setup.argtypes = [ctypes.c_int, ip, ctypes.c_int]


def top(L, eps_list, S):
    """Perron root of the product of rows with the given column-type vectors (applied right to left)."""
    n3 = 3 ** L
    digits = np.empty((L, n3), dtype=np.int8)
    t = np.arange(n3, dtype=np.int64)
    for y in range(L):
        digits[y] = t % 3
        t //= 3
    sig = (digits * np.array(eps_list[0], dtype=np.int8)[:, None]).sum(axis=0)
    sel = np.nonzero(sig == S)[0]
    del digits
    a, b = np.zeros(n3), np.zeros(n3)

    def mv(x):
        a[:] = 0.0
        a[sel] = x
        cur, nxt = a, b
        for k, eps in enumerate(reversed(eps_list)):
            s = S if (np.array(eps) == np.array(eps_list[0])).all() else -S
            lib.setup(L, np.array(eps, dtype=np.int32), s)
            lib.apply(cur, nxt)
            cur, nxt = nxt, cur
        return cur[sel].copy()

    n = len(sel)
    val = eigs(LinearOperator((n, n), matvec=mv), k=1, which="LR", v0=np.ones(n), tol=1e-13, ncv=12,
               return_eigenvectors=False)[0].real
    return np.log(val) / len(eps_list)


if __name__ == "__main__":
    for L in map(int, sys.argv[2:]):
        plus, minus = [1] * L, [-1] * L
        alt = [1 if y % 2 == 0 else -1 for y in range(L)]
        alt2 = [-e for e in alt]
        fc = top(L, [plus], L)
        fh = top(L, [plus, minus], L)
        fa = top(L, [alt], 0)
        fk = top(L, [alt, alt2], 0)
        print(f"L={L}: c={fc:.10f} h={fh:.10f} colalt={fa:.10f} check={fk:.10f} | h-c={fh - fc:.3e} "
              f"check-colalt={fk - fa:.3e} colalt-c={fa - fc:.3e} check-h={fk - fh:.3e}", flush=True)
