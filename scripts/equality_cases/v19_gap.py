"""Total Ih-Ic gap g(L) = log(||K|| / rho(K)) of the half-flux block on the width-2 torus of length L,
computed in the reduced 19-vertex model (see v19.cpp).  Floating point (ARPACK).
Usage: python3 v19_gap.py libv19.so L1 [L2 ...]
"""
import ctypes
import sys
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigs, eigsh

lib = ctypes.CDLL(sys.argv[1])
dp = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib.apply.argtypes = [dp, dp]
lib.setup.argtypes = [ctypes.c_int]


def solve(L):
    lib.setup(L)
    n3 = 3 ** L
    idx = np.arange(n3, dtype=np.int64)
    digits = np.empty((L, n3), dtype=np.int8)
    t = idx.copy()
    for y in range(L):
        digits[y] = t % 3
        t //= 3
    sel = np.nonzero(digits.sum(axis=0) == L)[0]
    dg = digits[:, sel]
    del digits
    rev_code = np.zeros(len(sel), dtype=np.int64)
    for y in range(L):
        rev_code += dg[L - 1 - y].astype(np.int64) * 3 ** y
    pos = np.full(n3, -1, dtype=np.int32)
    pos[sel] = np.arange(len(sel), dtype=np.int32)
    rev = pos[rev_code]
    del pos
    mu = 2.0 ** (dg == 1).sum(axis=0)
    del dg
    dense_in, dense_out = np.zeros(n3), np.zeros(n3)

    def B(x):
        dense_in[sel] = x
        lib.apply(dense_in, dense_out)
        return dense_out[sel].copy()

    Kt = lambda x: B(x[rev])[rev]
    n = len(sel)
    v0 = np.ones(n)
    rho = eigs(LinearOperator((n, n), matvec=B), k=1, which="LR", v0=v0, tol=1e-13, ncv=12,
               return_eigenvectors=False)[0].real
    sq = np.sqrt(mu)
    H = LinearOperator((n, n), matvec=lambda x: sq * Kt(B(x / sq)))
    s2 = eigsh(H, k=1, which="LA", v0=v0, tol=1e-13, ncv=12, return_eigenvectors=False)[0]
    return n, rho, np.sqrt(s2)


if __name__ == "__main__":
    for L in map(int, sys.argv[2:]):
        n, rho, sig = solve(L)
        print(f"L={L} words={n} rho={rho:.9f} norm={sig:.9f} g={np.log(sig / rho):.6e} g/(4L)={np.log(sig / rho) / (4 * L):.4e}", flush=True)
