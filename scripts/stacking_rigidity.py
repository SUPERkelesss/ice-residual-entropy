"""Exact small-torus checks for paper/stacking-rigidity.md. Python 3.10+, NumPy.

Use Z/7 with e1 -> 1, e2 -> 3. The observed seam is a full seven-slot
face, so the test intentionally does not address thermodynamic convergence.
"""
from fractions import Fraction

import numpy as np

N = 7
D = 1 << N
ALL = D - 1


def check(b, name):
    if not b:
        raise AssertionError(name)


def roll(x, j):
    return ((x << j) | (x >> (N-j))) & ALL


def layers():
    # For each internal assignment there is one completion by parity.
    # The arrow tensor accepts it exactly when neither end has a flat triple.
    m = [[0]*D for _ in range(D)]
    k = [[0]*D for _ in range(D)]
    pow3 = [3**i for i in range(2*N+1)]
    for s in range(D):
        u = roll(s, 1)
        for t in range(D):
            v = roll(t, 3)
            for r in range(D):
                a, b = r ^ u ^ v, r ^ s ^ t
                flat = 2*N - ((r ^ u) | (r ^ v)).bit_count() - ((r ^ s) | (r ^ t)).bit_count()
                m[a][b] += pow3[flat]
                if not flat:
                    k[a][b] += 1
    return np.array(m, dtype=object), np.array(k, dtype=object)


def toggle_mask(tau):
    # Realize a top toggle by paths on the +1 cycle.
    # Flip the edge V_i U_{i+1} and the corresponding same-site edge at U_{i+1}.
    s = next(j for j in range(D) if (j ^ roll(j, 1)) == tau)
    return roll(s, 1), s


def fillings(b):
    # Independent terminal-conditioned generator. All internal choices
    # are parametrized by the two nontrivial edge directions.
    for s in range(D):
        for t in range(D):
            yield b ^ s ^ t, s, t


def weight(x):
    r, s, t = x
    u, v = roll(s, 1), roll(t, 3)
    h = sum(1 for j in range(N) for l, z in ((s,t),(u,v))
            if ((r >> j) & 1) == ((l >> j) & 1) == ((z >> j) & 1))
    return r ^ u ^ v, r ^ s ^ t, 3**h


def main():
    m, k = layers()
    h = np.array([[(-1)**((a & b).bit_count()) for b in range(D)]
                  for a in range(D)], dtype=object)
    hk = h @ k @ h
    for a in range(D):
        for b in range(D):
            diff = a.bit_count() - b.bit_count()
            if diff % 2:
                check(hk[a,b] == m[a,b] == 0, "parity blocks")
            else:
                check(D * int((-1)**((diff//2) % 2)) * hk[a,b] == m[a,b],
                      "phase and normalization")
    print("Hadamard conjugation:", D*D, "entries")

    counts, c = k @ k @ k, m @ m @ m
    z = np.trace(counts)
    check(np.trace(c) == D**6*z, "closed count")
    found = []
    for tau in range(1, D):
        if tau.bit_count() % 2:
            continue
        g = h[tau]
        # O = diag(g) J - J diag(g). After conjugation the entry
        # (0,tau) equals -D times the real phase.
        diff = sum((counts @ g) - (g @ counts))
        phase = (-1)**(tau.bit_count()//2)
        skew = c[tau,0] - c[0,tau]
        check(diff * D**6 == -D*phase*skew, "open window insertion")
        if diff:
            found.append((abs(diff), tau, diff))
    check(found, "nonzero control")
    _, tau, diff = max(found)
    print("closed Z =", z, "nonzero spin tests =", len(found),
          "mask =", tau, "cut skew / Z =", Fraction(diff, z))

    # Test the local trial identity without approximating Perron vectors.
    # For two arbitrary positive exterior weights f, r, take ell = M^T f
    # and pi proportional to ell*r. The conditional layer law is exact.
    f = np.array([1+i for i in range(D)], dtype=object)
    r = np.array([1+(3*i) % 11 for i in range(D)], dtype=object)
    ell = m.T @ f
    normalizer = ell @ r
    dr, ds = toggle_mask(tau)
    means = {}
    for b in (0, tau):
        old = new = 0
        for x in fillings(b):
            tx = x[0] ^ dr, x[1] ^ ds, x[2]
            a, b0, w = weight(x)
            other, b1, wt = weight(tx)
            check((a,b0,b1) == (other,b,b ^ tau), "path flip endpoints")
            old += f[a]*w
            new += f[a]*wt
        check((old,new) == (ell[b],ell[b ^ tau]), "path flip contraction")
        means[b] = Fraction(new, old)
    obs = (ell[tau]*r[tau]*means[tau] - ell[0]*r[0]*means[0])/normalizer
    expected = Fraction(ell[0]*r[tau] - ell[tau]*r[0], normalizer)
    check(obs == expected and obs != 0, "trial skew sign")
    for wx in (1,3,9):
        for wy in (1,3,9):
            for fx in (1,3,9):
                for fy in (1,3,9):
                    check(wx*wy*Fraction(fx,wx) - fx*fy*Fraction(wy,fy) == 0,
                          "zero mean in an orbit")
    print("trial skew =", obs, "and two-state conditional cancellations verified")


if __name__ == "__main__":
    main()
