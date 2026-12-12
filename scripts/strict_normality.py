"""Integer certificate for strict per-site nonnormality of the ice transfer.

Run with Python >= 3.10. No packages or input files required.
Coordinates are in the basis D = {0, e1, e2}. A node is (sheet, type, x, y).
Throughout the calculation all lateral cut edges point out of the interior.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def check(ok):
    if not ok:
        raise AssertionError("certificate failed")


S = {(x, y) for x, y in product(range(-2, 3), repeat=2)
     if abs(x + y) <= 2} - {(2, 0), (-2, 0), (0, 2)}
EXITS = [(-1, -1), (0, 1)]
EXPECTED = {1: [19840, 31472], -1: [19840, 44104]}


def triangle(p, d):
    x, y = p
    return {(x, y), (x + d, y), (x, y + d)}


def geometry(d):
    # Each member of S has exactly these three neighboring centers.
    centers = set().union(*(triangle(q, -d) for q in S))
    k = {p: len(S & triangle(p, d)) for p in centers}
    check(len(S) == 16 and Counter(k.values()) == {1: 9, 2: 6, 3: 9})
    inner = {p for p in centers if k[p] >= 2}
    mixed = centers - {p for p in centers if k[p] == 3}
    edges = set()
    for p in inner:
        edges.add(((0, 'V', *p), (1, 'V', *p)))
        for i, q in product(range(2), triangle(p, d) & S):
            edges.add(((i, 'V', *p), (i, 'U', *q)))
    check(len(edges) == 93 and len(mixed) == 15)
    return edges, mixed


def count_graph(edges, exit_site):
    # Eliminate one vertex at a time. State = unsatisfied indegrees.
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    todo = set(adj)
    check(len(todo) == 62)
    check(sum(4 - len(adj[v]) - (v[1] == 'U') for v in adj) == 30)
    order, frontier = [], set()
    while todo:
        def score(v):
            return len(adj[v] & todo) - (v in frontier), -len(adj[v] & frontier), v
        a = min(todo, key=score)
        todo.remove(a)
        order.append(a)
        frontier.discard(a)
        frontier.update(adj[a] & todo)
    index = {v: i for i, v in enumerate(order)}
    right = [tuple(index[w] - i - 1 for w in adj[v] if index[w] > i)
             for i, v in enumerate(order)]

    @lru_cache(None)
    def visit(demand):
        if not demand:
            return 1
        nbrs = right[len(order) - len(demand)]
        if not 0 <= demand[0] <= len(nbrs):
            return 0
        total = 0
        for out in combinations(nbrs, len(nbrs) - demand[0]):
            rest = list(demand[1:])
            for j in out:
                rest[j] -= 1
            total += visit(tuple(rest))
        return total

    answer = visit(tuple(2 - int(v[1] == 'U' and v != (0, 'U', *exit_site))
                         for v in order))
    visit.cache_clear()
    return answer


def sheet(d, exit_site):
    # Independent count. Generate the geometry from a bounding box.
    # Multiply elementary symmetric polynomials, one for each exposed U.
    # A monomial records how many U -> V arrows reach each center V.
    centers = [p for p in product(range(-4, 5), repeat=2)
               if sum(q in S for q in (p, (p[0]+d, p[1]), (p[0], p[1]+d))) >= 2]
    check(len(centers) == 15)
    poly = Counter({(0,) * len(centers): 1})
    for x, y in sorted(S):
        neighbors = [j for j, (u, v) in enumerate(centers)
                     if (x-u, y-v) in [(0, 0), (d, 0), (0, d)]]
        # U needs two outgoing arrows, less the lateral exits and terminal exit.
        take = len(neighbors) - 1 - int((x, y) == exit_site)
        if take < 0:
            return {}
        new = Counter()
        for js in combinations(neighbors, take):
            for powers, coef in poly.items():
                if all(powers[j] < 2 for j in js):
                    term = list(powers)
                    for j in js:
                        term[j] += 1
                    new[tuple(term)] += coef
        poly = new
    return {k: v for k, v in poly.items() if min(k) >= 1}


def count_sheets(d, exit_site, other):
    # The same middle edge enters one and only one end.
    return sum(v * other.get(tuple(3-a for a in k), 0)
               for k, v in sheet(d, exit_site).items())

def match(mixed, d):
    # Route each lateral cut edge to a different site outside S.
    used = {}

    def augment(p, visited):
        for q in sorted(triangle(p, d) - S - visited):
            if q in visited:
                continue
            visited.add(q)
            if q not in used or augment(used[q], visited):
                used[q] = p
                return True
        return False

    for p in sorted(mixed):
        check(augment(p, set()))
    check(len(used) == len(mixed) and set(used.values()) == mixed)
    return {p: q for q, p in used.items()}


def check_double(edges, mixed, d):
    # The two copies are joined at both exposed faces. Construct H.
    routes = match(mixed, d)
    graph = defaultdict(set)

    def connect(a, b):
        check(a != b and b not in graph[a])
        graph[a].add(b)
        graph[b].add(a)

    for c in (0, 1):
        for a, b in edges:
            connect((c, *a), (c, *b))
        for i, p in product(range(2), mixed):
            t = triangle(p, d)
            v = (c, i, 'V', *p)
            if len(t & S) == 1:
                connect((c, i, 'U', *next(iter(t & S))), v)
            connect(v, (c, i, 'U', *routes[p]))
    for i, q in product(range(2), S | set(routes.values())):
        connect((0, i, 'U', *q), (1, i, 'U', *q))
    check(Counter(map(len, graph.values())) == {4: 124, 2: 96})
    check(all(max(abs(x), abs(y)) <= 3 for c, i, t, x, y in graph))
    seen, todo = set(), [next(iter(graph))]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(graph[v] - seen)
    check(len(seen) == len(graph) == 220)
    check(sum(map(len, graph.values())) // 2 == 344)
    # Verify all edges against the local adjacency of the doubled slab.
    for (c, i, typ, x, y), nbrs in graph.items():
        s = d if typ == 'V' else -d
        other = 'U' if typ == 'V' else 'V'
        allowed = {(c, i, other, x, y), (c, i, other, x+s, y),
                   (c, i, other, x, y+s)}
        allowed.add((c, 1-i, typ, x, y) if typ == 'V'
                    else (1-c, i, typ, x, y))
        check(nbrs <= allowed)


def main():
    results = {}
    for d in (1, -1):
        edges, mixed = geometry(d)
        check_double(edges, mixed, d)
        plain = sheet(d, None)
        direct = [count_graph(edges, q) for q in EXITS]
        split = [count_sheets(d, q, plain) for q in EXITS]
        check(direct == split == EXPECTED[d])
        print(f"d={d:+d}   graph={direct}   sheets={split}   H verified")
        results[d] = direct
    a, b = results[1], results[-1]
    a2, b2 = [sum(v*v for v in w) for w in (a, b)]
    dot = sum(x*y for x, y in zip(a, b))
    q2 = Fraction(dot**2, a2*b2)
    check(0 < q2 < 1)
    # Cauchy-Schwarz puts the entire q^2 penalty on the + doubled slab.
    alpha = Fraction(a2, 2**(344-220+1))
    loss = (1-q2) * alpha / 4**96
    rate = loss / (2*49)
    check(rate > Fraction(1, 10**90))
    print("q^2 =", q2)
    print("rate lower bound =", rate)
    print("PASS: limiting log fidelity per slot < -10^(-90)")


if __name__ == '__main__':
    main()
