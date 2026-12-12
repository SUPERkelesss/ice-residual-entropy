"""Side-preserving automorphisms of one honeycomb layer on the torus and the induced invariance of K^n 1.

An automorphism is a pair (sU, sV) of cell permutations with sU(N(p)) = N(sV(p)), N(p) = {p, p+e1, p+e1+e2}
the U-neighbours of V(p).  Then K[sU a][sV b] = K[a][b].  Let phi(sU) = sV.  A cell permutation s with
phi^n(s) defined for all n leaves every K^n 1, hence the Perron vectors, invariant.  The script lists
that group S_inf, compares it with the translations, and counts flux-block masks whose inversion is not
in their orbit under S_inf and complementation.
Usage: python3 layer_aut.py n1 n2 k [m]
"""
import sys

n1, n2, k = map(int, sys.argv[1:4])
N = n1 * n2


def cell(x, y):
    q = y // n2
    y -= q * n2
    x = (x - q * k) % n1
    return x * n2 + y


coords = [(x, y) for x in range(n1) for y in range(n2)]
nbr = [tuple(sorted((cell(x, y), cell(x + 1, y), cell(x + 1, y + 1)))) for x, y in coords]
if len(set(nbr)) < N or any(len(set(t)) < 3 for t in nbr):
    print("degenerate torus (repeated neighbours)")
triple_to_v = {t: p for p, t in enumerate(nbr)}
vs_of_u = [[p for p in range(N) if u in nbr[p]] for u in range(N)]

auts = []
img = [-1] * N
used = [False] * N


def consistent(u):
    for p in vs_of_u[u]:
        t = nbr[p]
        if all(img[w] >= 0 for w in t):
            if tuple(sorted(img[w] for w in t)) not in triple_to_v:
                return False
    return True


order = []
seen = set()
frontier = [0]
while frontier:  # breadth-first order so constraints bite early
    u = frontier.pop(0)
    if u in seen:
        continue
    seen.add(u)
    order.append(u)
    for p in vs_of_u[u]:
        frontier.extend(nbr[p])


def search(i):
    if i == N:
        sV = tuple(triple_to_v[tuple(sorted(img[w] for w in nbr[p]))] for p in range(N))
        auts.append((tuple(img), sV))
        return
    u = order[i]
    for c in range(N):
        if not used[c]:
            img[u] = c
            used[c] = True
            if consistent(u):
                search(i + 1)
            used[c] = False
            img[u] = -1


search(0)
phi = dict(auts)
S = set(phi)
changed = True
while changed:
    changed = False
    for s in list(S):
        if phi[s] not in S:
            S.discard(s)
            changed = True
trans = {tuple(cell(x + tx, y + ty) for x, y in coords) for tx in range(n1) for ty in range(n2)}
inv = tuple(cell(-x, -y) for x, y in coords)
print(f"torus ({n1},{n2},{k}) N={N}: side-preserving automorphisms {len(auts)}, S_inf {len(S)}, "
      f"translations {len(trans)}, translations in S_inf {len(trans & S)}, inversion in S_inf {inv in S}")


def act(mask, perm):
    r = 0
    for c in range(N):
        if mask >> c & 1:
            r |= 1 << perm[c]
    return r


full = (1 << N) - 1
ms = [int(sys.argv[4])] if len(sys.argv) > 4 else range(N + 1)
gens = list(S)
for m in ms:
    masks = [a for a in range(1 << N) if bin(a).count("1") == m]
    seen = set()
    norb = chiral = 0
    for a in masks:
        if a in seen:
            continue
        orbit = {act(a, p) for p in gens}
        if 2 * m == N:
            orbit |= {full ^ b for b in orbit}
        seen |= orbit
        norb += 1
        chiral += act(a, inv) not in orbit
    print(f"  m={m}: {norb} orbits, {chiral} chiral")
