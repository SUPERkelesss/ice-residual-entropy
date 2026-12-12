# Strict nonnormality per site for the cubic ice transfer matrix

12 December 2026. Equal weights, two arrows in and two out, natural logarithms.

## Result

On the transverse torus $Q$ of side lengths $a,b\ge7$, put $N=ab$ and let $K$ be the single-layer transfer matrix, with two oxygen vertices per transverse slot. Set $A=KK^\top$, $B=K^\top K$ and

$$
F_Q=\frac{\langle A,B\rangle_F}{\|A\|_F\|B\|_F},\qquad
M=\lfloor a/7\rfloor\lfloor b/7\rfloor .
$$

**Theorem.** With
$$
\delta=\left(1-\frac{193746105171441}{197579712533041}\right)
\frac{19840^2+31472^2}{2^{125}4^{96}},
$$
we have $F_Q^2\le(1-\delta)^M$. In particular,
$$
0<\mathcal N=\lim_{a,b\to\infty}F_Q^{1/N}
\le \exp(-\delta/98)<\exp(-10^{-90})<1.
$$

[Xu, Lin and Zhang, Phys. Rev. B 113, 214416 (2026)](https://doi.org/10.1103/3myh-6pdf) introduced this diagnostic in [Eqs. (11)–(12)](https://arxiv.org/html/2511.22477v3#S3) and estimated it numerically at about 0.99990325. The bound certifies strictness and is much too weak to test their reported precision. We also deduce strict maximality of alternating stacking in a slab closed after four layers. Whether the ideal bulk entropies agree in **three** dimensions remains open.

## Two slabs and a saturated cut

Let $D=\{(0,0),(1,0),(0,1)\}$. Each $V(p)$ joins the three $U$ sites in $p+D$. Each site has one additional vertical edge, below at $U$ and above at $V$. Bit 1 on either face denotes a downward arrow. Thus $K_{xy}$ counts fillings with bottom and top bits $x,y$. Exchanging the sublattices and reversing arrows gives the transpose layer with offsets $-D$.

For $A_{xy}=\sum_z K_{xz}K_{yz}$, turn over the second sheet and reverse its arrows. The two sheets now join at corresponding $V$ sites and expose two sets of $U$ terminals. An exposed arrow enters sheet zero when its $x$ bit is zero and enters sheet one when its $y$ bit is one. For $B$ the terminal convention is identical and the offsets change sign. Write $T_d(p)=p+dD$ with $d=+1$ for $A$ and $d=-1$ for $B$.

Joining each slab to a reversed copy on both exposed faces gives a four-regular graph. Its count is $Z_A=\sum A_{xy}^2$ or $Z_B=\sum B_{xy}^2$. Joining opposite slab types gives $Z_{AB}=\sum A_{xy}B_{xy}$. Cyclicity gives

$$
Z_A=Z_B=\operatorname{tr}(A^2),\quad
Z_{AB}=\operatorname{tr}(AB)=\|K^2\|_F^2,\quad
F_Q=Z_{AB}/Z_A.
$$

In particular the numerator counts the cyclic word $++--$.

Take the 16 sites
$$
S=\{(x,y):\max(|x|,|y|,|x+y|)\le2\}
\setminus\{(2,0),(-2,0),(0,2)\}.
$$
In each sheet keep $U(S)$ and each $V(p)$ with $k(p)=|T_d(p)\cap S|\ge2$. For either sign, 9, 6 and 9 centers have $k=1,2,3$, respectively. A mixed triangle ($k=1,2$) contributes one lateral cut edge. The interior has 62 vertices, 93 internal edges, 30 lateral cut edges and 32 exposed terminals.

Consider two patterns. Exactly one exposed terminal points out, at $(-1,-1)$ or $(0,1)$ in sheet zero. The net inflow of 30 forces every lateral cut edge out. Consequently both patterns have precisely the same exterior constraints, even when the exterior admits no filling. The internal counts are

| Slab | First exit | Second exit |
| --- | ---: | ---: |
| $A$ | 19840 | 31472 |
| $B$ | 19840 | 44104 |

Here are two ways to reproduce these small integers. Eliminate vertices in any order. For each vertex choose its remaining required indegree from the undecided incident edges, direct the rest out and update the neighbors' demands. Impossible branches count zero and the empty graph counts one. Alternatively, in each sheet attach a variable to each retained $V$. For a retained $U$ with $r$ internal neighbors, multiply the elementary symmetric polynomial on their variables of degree $r-1$ minus one more for an exit, interpreting negative degrees as zero. This picks the outgoing edges after accounting for $3-r$ outgoing lateral edges. Combine the two sheets by retaining exponent vectors with entries 1 or 2 that sum coordinatewise to 3. This gives the unique orientation of every middle edge. The [integer checker](../scripts/strict_normality.py) implements both algorithms with independently generated incidences.

Let $u,v$ denote the two rows and $q$ their cosine. Then
$$
q^2=\frac{(u\cdot v)^2}{\|u\|^2\|v\|^2}
=\frac{193746105171441}{197579712533041}<1.
$$

## A moment bound for the overlap

Center one copy of the cut in each of $M$ disjoint seven-by-seven boxes. Call a box hit if either pattern occurs. Coarsen the pair of boundary strings by forgetting which of the two patterns appears at every hit and retaining all other data. Over a record $i$ with $k_i$ hits, the two amplitude vectors are exactly $c_i u^{\otimes k_i}$ and $d_i v^{\otimes k_i}$ for nonnegative exterior counts $c_i,d_i$. This follows from the forced cut edges. It makes no assumption of stochastic independence.

Let $P_i,Q_i,R_i$ be the sums on the record of $A_{xy}^2/Z_A,B_{xy}^2/Z_B,A_{xy}B_{xy}/\sqrt{Z_A Z_B}$, respectively. Since $R_i^2=q^{2k_i}P_iQ_i$, Cauchy–Schwarz gives
$$
F_Q^2\le \left(\sum_i q^{2k_i}P_i\right)\left(\sum_i Q_i\right)
=\mathbb E_{Z_A}[(q^2)^X],
$$
where $X$ counts hits under a uniform Eulerian orientation of the doubled $A$ slab. A lower bound on the mean of $X$ alone would not suffice.

## Local isolation in the doubled graph

In each sheet route every mixed center $p$ to a distinct $h(p)\in T_+(p)\setminus S$. One matching, with columns paired in order, is

~~~text
p   (-3,1) (-3,2) (-2,-1) (-2,0) (-2,2) (-1,-2) (-1,2) (0,-3)
h   (-3,2) (-3,3) (-2,-1) (-2,0) (-2,3) (-1,-2) (-1,3) (0,-3)
p   (0,1) (1,-3) (1,0) (1,1) (2,-3) (2,-2) (2,-1)
h   (0,2) (1,-3) (2,0) (1,2) (2,-3) (3,-2) (3,-1)
~~~

For $k=2$ the cut edge reaches $U(h(p))$ directly. For $k=1$ follow the cut edge to $V(p)$ and take one more edge to $U(h(p))$. Copy these paths in the reversed slab, connecting corresponding external endpoints across the exposed faces. Include both interiors and all corresponding internal terminal connections. The resulting connected Eulerian subgraph $H$ contains 124 degree-four vertices and 96 degree-two vertices (15 new $U$ and 9 new $V$ per sheet per copy). It has 344 edges. The checker verifies adjacency, connectivity and containment in the box.

Any two Eulerian orientations of $H$ differ on an even edge set determined by its non-tree edges. Thus there are at most $2^{344-220+1}=2^{125}$ orientations. For either exit choose independent fillings of the two interiors, reverse the second one and direct the routing paths from the first to the second. A uniform orientation of isolated $H$ therefore has hit probability at least $\alpha=(19840^2+31472^2)/2^{125}$.

Pair the four half-edges at every vertex of the full graph. Sample a system of pairings with probability proportional to $2^c$, where $c$ is the resulting number of circuits, and orient the circuits independently and uniformly. Each Eulerian orientation has two compatible pairings per vertex, so its marginal is uniform.

Conditional on all other pairings, the exterior connects the four half-edges at a vertex by two paths. One pairing closes two circuits, the other two close one each. The three conditional probabilities are a permutation of $1/2,1/4,1/4$. The lower bound survives partial conditioning.

A box is isolated when the two edges of $H$ are paired together at all 96 degree-two vertices. Even conditional on the isolation indicators of the other boxes its probability is at least $p=4^{-96}$ by successive exposure. Given the set of isolated boxes, the circuit weights factor over their interiors and the remainder. Non-isolation of other boxes is a condition on that remainder. Thus each isolated $H$ independently has its uniform Eulerian orientation, with the same counting argument at its degree-four vertices and unique internal pairings at degree two.

Let $Y$ count isolated boxes. Discarding hits elsewhere and then integrating the isolation indicators one at a time gives
$$
\mathbb E[(q^2)^X]\le\mathbb E[(1-(1-q^2)\alpha)^Y]
\le (1-(1-q^2)\alpha p)^M .
$$
For the last inequality the conditional expectation of each successive factor is at most $1-(1-q^2)\alpha p$ given the preceding indicators. This proves the finite bound.

## Limits and the four-layer extremum

Rewiring $m$ edges changes the number of circuits of any fixed vertex pairing by at most $m$, since only circuits using rewired edges change. Thus the log count changes by at most $m\log 2$. Tile a common multiple of two rectangular tori separately by each rectangle, reconnecting the tiles into disjoint tori. For a four-layer word, at most $4(1/a+1/b)$ edges per slot change for each tiling with tile size $a,b$. The normalized log counts form a Cauchy family. They are bounded between 0 and $16\log 2$. This proves existence and positivity of the per-slot fidelity limit. Now use $M/N\to 1/49$ and $\log(1-\delta)\le-\delta$.

Every nonalternating cyclic word of length four can be rotated so that its first two letters coincide. Split it into pairs $C,D'$. Then $\|C\|_F^2=Z_{AB}$ and $\|D'\|_F^2\le Z_A$. Hence $\operatorname{tr}(CD')\le Z_A\sqrt{F_Q}$. For the all-cubic word the bound improves to $Z_AF_Q$. Dividing log counts by $8N$ gives a strict limiting gap of at least $-\log\mathcal N/16$ for each nonalternating word and at least $-\log\mathcal N/8$ for the all-cubic word.

## Limits of the conclusion

The matrix with rows $(3,1,2),(2,2,2),(1,3,2)$ has all row and column sums 6, hence spectral radius and operator norm both 6. Its two Gram matrices have inner product 1300 and squared Frobenius norms 1312. Tensor powers thus have fidelity per factor $325/328$ while retaining exact equality of norm and spectral radius. Even on the $2\times 3$ ice cylinder with offsets $0,e_1,e_1+e_2$ the two four-layer counts are 2011297230 and 2011213422 while the infinite-height entropies agree.

For the relation between periodic repetition, bulk equality and uniqueness of the maximizer, see [Extremal rigidity and the density of stacking faults](stacking-rigidity.md).

Run the following from the repository root. The first script requires only Python 3.10 or newer. The second uses NumPy, with optional gmpy2 for speed.

~~~sh
python3 scripts/strict_normality.py
python3 scripts/normality_moments.py --ten
cd lean
lake build IceEntropy.NormalityGap
~~~

[The Lean module](../lean/IceEntropy/NormalityGap.lean) checks the coarse-record Cauchy–Schwarz step, the amplification lemma under the weighted conditional mass assumption, and the numerical bound on the rate. The graph arguments, enumeration and thermodynamic limit are separate from the formalization.
