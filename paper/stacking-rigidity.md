# Extremal rigidity and the density of stacking faults in ice I

Research note, 12 December 2026. The three-dimensional entropy gap remains open. This note relates uniqueness of the two extremizers to that gap and gives a finite certificate criterion for strict inequality.

[Statement](#1-statement) · [Thickness criterion](#9-a-necessary-and-sufficient-finite-height-criterion) · [Integer test](#10-a-one-parameter-test-and-a-finite-integer-certificate) · [Verification](#numerical-controls-with-exact-signs)

The graph and limit proofs are written arguments. Lean verifies the dyadic matrix estimate. Exact computations test local identities and small cross-sections.

## 1. Statement

Use the equal-weight ice rule. A layer consists of $U(p),V(p)$ for planar slots $p$. In layer $\sigma\in\{+,-\}$ join $V(p)$ to $U(p+\sigma d)$ for $d\in\{0,e_1,e_2\}$ and to $U(p)$ of the next layer. Every vertex must have two incoming and two outgoing arrows. Write $s(w)$ for log counts per vertex in the three-dimensional limit of periodic repetition of a word $w$. Write $c,h$ for constant and alternating words, respectively. Let $a(w)$ be the fraction of **changes** of sign, counting the last-to-first join. Thus $a(c)=0,\ a(h)=1$. All transverse and vertical sizes tend to infinity. Slot coordinates are identified at the closing seam.

**Theorem.** Exactly one of the following holds.

1. All periodic stackings have the same entropy. All one-sided infinite stackings have the same free boundary law.
2. There exist $u,v>0$, independent of the period, such that
$$
u\,a(w)\le s(w)-s(c)\le(\log 2)\,a(w),\qquad
v\,(1-a(w))\le s(h)-s(w)\le\tfrac12(\log 2)(1-a(w)).
$$
In this case the two cubic free boundary laws differ, as do the two alternating free boundary laws.

In the second case one may take $v=s(h)-s(++--)$. In particular
$$
s(h)=s(c)\quad\Longleftrightarrow\quad s(h)=s(++--)
\quad\Longleftrightarrow\quad
\text{some nonalternating periodic word maximizes the entropy}.
$$
The analogous assertion holds for a nonconstant minimizer. The word $++--$ here is **periodically repeated**, unlike the single four-layer trace in [the normality result](normality.md).

[Chen and Ran, §5](https://arxiv.org/html/2608.07613v2#S5) ask about equality, uniqueness of the maximum and minimality of the cubic word. The [earlier comparison](stacking-entropy.pdf) gives the two weak extrema. Here the questions of endpoint equality and failure of uniqueness coincide, and strict separation, if present, has a uniform cost per fault. The proof does **not** decide which alternative holds.

## 2. Counts and limits

At a four-valent vertex pair its four half-edges into two pairs. This decomposes a finite graph, possibly with free stubs, into circuits and open paths. Orient each component in one of two directions. A legal orientation admits exactly two compatible pairings per vertex. Thus uniform orientations are sampled by weighting pairing systems by $2^{\#\text{circuits}+\#\text{paths}}$ and orienting their components independently. For distinct free stubs $i,j$ with outward spins $s_i,s_j=\pm1$, their correlation is minus their pairing probability $p(i,j)$. Joining them multiplies the count by $(1+p(i,j))/2\in[1/2,1]$.

Consequently cutting $b$ bonds changes log counts by at most $b\log 2$. Rectangular free boxes and periodic boxes have the same limiting pressure: tile common multiples of any two boxes aligned to periods, paying the boundary-to-volume ratio of each. This also proves convergence with no condition on aspect ratios. Throughout, $Q$ denotes a rectangular transverse torus of $N$ slots. In the transfer matrix $K$ the row and column bits specify downward arrows below and above a positive layer. Interchanging sublattices and reversing arrows gives $K^\top$ for a negative layer. Let $W$ be the product for a word of length $L$. Then
$$
s(w)=\lim_Q\frac{\log\rho(W)}{2NL},\qquad
s(c)=\lim_Q\frac{\log\rho(K)}{2N},\qquad
s(h)=\lim_Q\frac{\log\|K\|_2}{2N}.
$$
Indeed the sum of entries of $W^j$ counts free end faces and has $j$th-root limit $\rho(W)$. The two-face gluing penalty is at most $N\log 2$ for any height, so these iterated limits agree with the joint limit. Norm submultiplicativity gives $s(w)\le s(h)$. The trial law in §7 gives $s(c)\le s(w)$.

Two easy estimates will be useful. For a constant run of length $r$, the sum of matrix entries is at most $2^N\operatorname{tr}(K^r)\le 4^N\rho(K)^r$ by gluing and the dimension bound. Cut the cyclic word into constant runs to obtain the first upper bound in §1 when there is a change. For an alternating run of length $r$ its matrix has norm $\|K\|_2^r$ by singular value decomposition, so its entry sum is at least that large. Glue the alternating runs at the equal-letter joins at cost at most $N\log 2$ per join. This gives the second upper bound. The pure cases follow directly.

## 3. Free faces and adding a layer

Read a half-stack from its exposed face inward. Viewing the other side of a seam in this convention reverses the word and changes all signs. Bits can be complemented simultaneously by arrow reversal. Denote the limiting law of the exposed stubs by $P(\sigma_1\sigma_2\cdots)$.

We supply the two facts about these laws that are needed below. They extend the free-prism arguments in the project's free-face manuscript to arbitrary signs.

**Monotonicity.** For an even set $S$ of retained free ports let $q(S)=(-1)^{|S|/2}\mathbb E\prod_{i\in S}s_i$. It is the probability of internal matching of $S$. If a finite graph $G$ is extended to $G'$ by attaching any graph with unpinned arrows away from those ports, then
$$
0\le q_{G'}(S)-q_G(S)\le
\sum_{\{i,j\}\subset S}(p_{G'}(i,j)-p_G(i,j)).
$$

For clarity, sample independent uniform orientations on $G'$ and $G$. On common edges and common half-edges label their disagreement by one, agreement by zero. At each old vertex each label is balanced. Pair incoming with outgoing half-edges uniformly within labels in the first copy, and without restrictions at new vertices. The number of choices at an old vertex depends only on the label counts. Given labels and pairings, every augmented component direction is therefore independent and fair. Recover the second copy by reversing the disagreement pieces on the old graph. The difference of the two moments equals twice the probability that $S$ is paired internally in the augmented graph and has an odd number of disagreement endpoints. At least one of its pairs then has distinct endpoint labels. The union bound and the two-port identity give the inequality. A direct joining wire is allowed as an extension.

Thus even moments converge along increasing free prisms by taking suprema. Odd moments vanish. This defines the free law, independent of cofinal exhaustion and invariant under transverse translation. If $A$ is the whole retained near face, an upper bound on the increment is
$$
\frac12\sum_{i\in S}\left(1-\sum_{j\in A\setminus\{i\}}p_G(i,j)\right).
$$

**The row deficit vanishes.** In a free $n\times n\times H$ prism consider paths connecting bottom to top. For any pairing vertex, given all others, any prescribed local pairing has conditional probability at least $1/6$ since the path count is fixed and the circuit count varies by at most one. At a cut above layer $z$ take the last upward crossings of all through paths. The remaining tails to the top use only the region above the cut. Tile the cut by squares of side at most $R$, in number $t\le4n^2/R^2$ for $n\ge R$. If $J$ paths traverse the prism, at least $(J-t)/R^2$ tiles have two or more cut stubs leading directly to distinct top ports through that upper region.

In every such tile select two such tails by a fixed rule using the upper region only. The two $V$ endpoints can be joined in layer $z$ within the tile by a simple path on at most $4R+1$ vertices: each axial step between neighboring $V$ sites uses one common $U$ in one of those two cells for either sign. Prescribe the pairings along the path including the two cut stubs. With conditional probability at least $6^{-(4R+1)}$ the two tails now belong to a top-to-top path whose lowest layer is $z$ and whose visits there lie in this tile. Such a path can be counted at most once over all cuts and tiles. There are at most $n^2/2$ top-to-top paths. Taking expectations yields
$$
\mathbb E J/n^2\le 4/R^2+R^2 6^{4R+1}/(2(H-1)).
$$
The lateral stubs add at most $4H/n$ to the average near-face deficit. In the infinite free law, the row sum of pairing probabilities is at most one and by translation invariance at least one minus this average, since all the finite pair probabilities increase. Take $n$, then $H$, then $R$ to infinity. The row sum is one. By monotonicity each fixed port's deficit in growing centered prisms tends to zero.

It follows that local near-face moments converge uniformly in arbitrary unpinned attachments on the far and lateral sides of a growing prism, provided its near face stays free. In particular a growing common prefix erases any remaining tail, and the two sides of a large window cut open inside a periodic graph converge separately to their respective half-space laws. For a varying tail use the deficit bound on the fixed common prism. No independence of the two sides is needed.

**Prepending respects equality.** If $P(x)=P(y)$ then $P(dx)=P(dy)$ for either sign $d$. First attach only a finite patch of the new layer. Every finite observation in that patch is obtained by contracting its finite counting tensor with the old free marginal on the attachment ports and normalizing. The denominator relative to disjoint counts is at least $2^{-b}$ for $b$ wires. Now enlarge the patch. The iterated limit is the cofinal supremum of the even moments of the combined graph by monotonicity, with lateral and unconnected stubs free. This proves the assertion, without a uniform estimate on the normalization as the patch grows. Denote this well-defined operation on free laws by $T_d$.

**If every free law is the same, all periodic rates coincide.** Build free rectangular boxes one sheet at a time, gluing the new sheet to the previous stack in lexicographic slot order. The isolated sheet count is independent of its sign by inversion. Each joining factor is $(1+p(i,j))/2$. For a fixed phase of a periodic sequence the factor at a slot far from all lateral sides and the initial end tends to the corresponding factor in a past half-stack with one new sheet and all lexicographically earlier joins. Indeed any such finite partial graph embeds after translation in this infinite graph, and contains arbitrarily large centered free subgraphs of it. Use monotonicity at the two still-free stubs. Boundary fractions vanish and log factors are bounded. The infinite factor for a given new sign depends on the past only through its free law, by the same finite-patch and cofinal-supremum argument as above, connecting only the earlier slots. If all past laws agree, the limiting log count per vertex is therefore a weighted average of the two constant-sign rates. Those rates agree by inversion.

## 4. A local obstruction to maximizing

Here is a way to test a seam without assuming uniqueness of an infinite-volume Gibbs state. Take a finite transverse patch $T$ and a real function $g$ of its bits invariant under simultaneous complementation. In the arrow basis let $J$ be the all-ones matrix on the patch and $D_g$ the diagonal matrix of $g$. The skew insertion
$$
O=D_gJ-JD_g
$$
acts as the identity **outside its support** (tensor with the exterior identity). Its normalized insertion in a closed count is the count ratio for cutting all bonds of $T$, times the difference of the two cut-side expectations of $g$. The ratio lies in $[1,2^{|T|}]$. If the two free laws on opposite sides of this seam differ, choose an even spin monomial with differing expectations, and then choose a fixed sufficiently large window $T$ containing its support. By §3 the normalized insertion has absolute value bounded away from zero on all sufficiently large periodic tori, in both dimensions and height.

We detail why this signed insertion can be repeated. Use a binary color on each edge with local tensor values $(3,0,1,0,3)$ by incident Hamming weight. Write $M$ for the positive-handed color transfer, and $S=(\operatorname{diag}(1,i)H_2)^{\otimes N}$ with $H_2$ the normalized two-by-two Hadamard matrix. Then $M=2^{2N}SKS^*$, with the transpose for a negative layer. Indeed a Hadamard on the four legs of the two-of-four tensor gives $(3/2,0,-1/2,0,3/2)$. Phases $i$ on color one at $U$ and $-i$ at $V$ cancel on contracted edges and reverse the sign at weight two. In particular a closed trace acquires the same scalar per layer with or without insertions. The arrow bits are selected edges in this representation, pointing from $U$ to $V$.

On $T$ the conjugate $C=S_T O S_T^*$ is **real skew-symmetric and parity preserving**. After the Hadamards, $J$ is supported only at the zero mask and $g$ has only even Fourier coefficients in the sense of even Hamming weight. Thus all nonzero entries connect the zero mask to even masks and their phase factors are real signs. Write $C$ as a finite linear combination of
$$
C_{E,\tau}=D_E X_\tau-X_\tau D_E,
$$
where $E$ is a single local mask event and $X_\tau$ toggles a nonempty even set. A fixed pair $(E,\tau)$ is sufficient along a subsequence when testing a nonzero mean.

For a monomial insertion $D_E X_\tau$, take the mask before the insertion to be $b$. In the next layer toggle the prescribed face bits and a finite set of internal edges pairing their endpoints by paths modulo two. This keeps even parity and the far face fixed. It is a bijection between ordinary fillings and the fillings with that mismatch. Denote the new-to-old layer weight ratio by $W_T(x)$, a bounded positive local function of the neighboring sheet $x$. The normalized skew insertion $C_{E,\tau}$ is the ordinary expectation of
$$
f=(\mathbf1_E(b)-\mathbf1_{\tau E}(b))\, W_T(x).
$$
For $C$ take the corresponding linear combination. The same construction works in the preceding sheet with the mask after the insertion fixed, reversing the sign of the event difference. For disjoint enclosing boxes, including the sites used by the paths, all changes commute and the weight ratios multiply. Thus inserting $I+tC$ on such boxes multiplies the closed count by **exactly** $\mathbb E\prod_j(1+t f_j)$. The scalar $t$ can have either sign and can be chosen small enough that each factor is strictly positive.

Suppose $w$ maximizes the bulk entropy. If the two free laws differ at one seam phase, apply the preceding construction at a positive density of translates on that seam and repeat at every second period. Use heights that are multiples of $2L$. All expectations are identical by periodic translation symmetry. Write $B_0$ for a bound on $|f|$ and $\eta>0$ for a lower bound on the absolute mean. Choose the sign of $t$ accordingly. With $r$ boxes, $|t|B_0\le1/2$, Jensen gives a log count increase of at least
$$
r\big(|t|\eta-t^2 B_0^2\big).
$$
On the other hand $\|I+tC\|_2\le(1+t^2\|C\|_2^2)^{1/2}$. In the arrow normalization the perturbed trace is at most $2^N\|K\|_2^{H}\exp(rt^2\|C\|_2^2/2)$ at height $H$. The unperturbed log count is $H\log\|K\|_2+o(NH)$ by maximality and §2. Since $r/(NH)$ is bounded below, a sufficiently small fixed $|t|>0$ contradicts these bounds. Hence **the two outward free laws agree at every seam of every maximizing periodic word**.

## 5. Backtracking forces equality of all faces

Number the layers by $i$ and denote the common outward law at the seam after layer $i$ by $P_i$. For a maximizing word, reading the two sides outward gives
$$
P_{i-1}=T_{\sigma_i} P_i,\qquad
P_i=T_{-\sigma_i}P_{i-1}.
$$
Suppose $\sigma_i=\sigma_{i+1}$. Then $P_i$ is fixed by both $T_+T_-$ and $T_-T_+$. Iterate either identity. The prefix erasure of §3 identifies $P_i$ with both alternating half-space laws. If these two laws agree, their common value $P$ satisfies $T_+P=T_-P=P$. Prepending arbitrary finite prefixes and using erasure again shows that every infinite word has law $P$. Section 3 now gives equality of all rates. Conversely if $s(h)=s(c)$ the constant word maximizes, so the same reasoning applies. Equality of the two constant half-space laws alone likewise implies a common fixed point of both maps and hence equality of all rates.

The above argument is specific to the physical model. For a general transfer matrix, equality of the largest singular value of the square with the square of the norm need not imply equality of spectral radius and norm.

## 6. Uniform penalty below the hexagonal maximum

Suppose $s(h)>s(c)$. Section 5 implies $s(++--)<s(h)$. From the $4$-layer repeated word,
$$
s(++--)=\lim_Q\frac{\log\|K^2\|_2}{4N}.
$$
In a long repetition of $w$ select disjoint equal-letter pairs. In a run of length $r$ one can select $\lfloor r/2\rfloor\ge(r-1)/2$. Thus at least half the equal joins can be used up to an end effect. For each such pair replace the trivial product bound by $\|K^2\|_2$ instead of $\|K\|_2^2$. Dividing by the vertex count and passing to the limit gives the bound
$$
s(h)-s(w)\ \ge\ (1-a(w))\,[s(h)-s(++--)] .
$$
This argument also covers a constant word by pairing consecutive letters. No single-four-layer trace estimate was used.

## 7. Uniform penalty above the cubic minimum

We give a finite-cross-section argument so that no Gibbs variational principle is needed. In the color basis $M$ is strictly positive on each parity block, since a connected layer with an even total number of prescribed terminal ones admits a solution to its parity equations on a spanning tree. In one block attaining the spectral radius $\lambda$ take positive left and right vectors $\ell,r$ with $\ell^\top r=1$. The stationary layer law assigns probability
$$
\mu(x)=\ell_a w(x)r_b/\lambda
$$
to each internal filling $x$ from $a$ to $b$, with local weight product $w(x)$. Both marginals equal $\pi_b=\ell_b r_b$. For a negative layer use the reflected law with the face order exchanged. Consecutive layers can thus be sampled by conditioning on the shared mask, with initial law $\pi$.

Let $\mathbb P$ be this trial law on a long word with free ends and $\mathbb Q$ the true color law proportional to the weight product, with partition sum $Z$. By the chain rule, or by telescoping the expected log endpoint factors using the common marginal,
$$
D(\mathbb P\Vert\mathbb Q)=\log Z-H\log\lambda-H_{\rm Sh}(\pi).
$$
Here $H$ counts layers and $H_{\rm Sh}$ is Shannon entropy. Free **color** end counts also have growth $\rho(W_{\rm col})$ by nonnegativity. Dividing by $2NH$, sending $H$ to infinity and then growing the cross-section gives $s(w)-s(c)$, since the color scalar cancels. This proves the weak minimum.

Assume now $s(h)>s(c)$. The two constant half-space laws differ by §5. Apply §4's cut test on the closed constant word, with heights tending to infinity first at fixed sufficiently large $Q$. The mean stays bounded away from zero in absolute value. In the limit it is an average of $\ell^\top C r$ over dominant parity blocks: each primitive block contributes its Perron projection to the normalized large power, and $C$ acts on a single patch. Consequently there is a dominant block and a term $C_{E,\tau}$ with
$$
|\ell^\top C_{E,\tau}r|\ge\epsilon>0
$$
uniformly for all sufficiently large $Q$. The choice can depend on $Q$, from a fixed finite list, by the triangle inequality. Translations preserve each parity block and its normalized Perron law, so all translates have the same mean.

At a $+-$ join the two incident layers $x,y$, after reflecting the second, are independent copies of $\mu$ conditional on their common output $b$. Choose a finite path realization $T$ of $\tau$ on that output and write $W(x)=w(Tx)/w(x)$. Put
$$
g(x,y)=\mathbf1_{\tau E}(b)W(x)-\mathbf1_E(b)W(y).
$$
Under the trial law
$$
\mathbb E g
=\sum_b(\mathbf1_{\tau E}(b)-\mathbf1_E(b))\ell_{\tau b}r_b
=\ell^\top C_{E,\tau}r,
$$
by changing variables on the flipped layer and using $\ell^\top M=\lambda\ell^\top$. Here $\tau$ acts only on the patch. Under the true law, condition on the two-point orbit of simultaneously applying $T$ in both layers and keeping all other data fixed. The conditional mean of $g$ vanishes: the indicator events swap and $w(Tx)w(Ty)W(Ty)=w(x)w(y)W(x)$, with the analogous identity for $y$.

Take disjoint transverse copies with at least $\beta N$ boxes per selected join for a fixed $\beta>0$ and large $Q$. Use every $+-$ join, which never shares a layer with another $+-$ join. The corresponding simultaneous flips generate a product of two-point orbits. Conditional on the orbit, $\mathbb Q$ is a product on the flip coordinates since the affected vertex sets are disjoint. Each $g$ depends on its own flip coordinate within that orbit. The relative entropy chain rule, subadditivity of entropy against a product reference, Pinsker's inequality and Jensen now give
$$
D(\mathbb P\Vert\mathbb Q)
\ \ge\ \sum_{\text{boxes }j}
\frac{(\mathbb E_{\mathbb P} g_j)^2}{2B_1^2},
\qquad B_1=\max\|g_j\|_\infty .
$$
Indeed one first takes conditional expectations on the orbit, where the reference means are zero, and then averages their squares. A common finite $B_1$ works for all the finitely many witnesses. The density of $+-$ joins tends to $a(w)/2$. This proves §1 with $u=\beta\epsilon^2/(8B_1^2)$ and completes the proof.

## 8. Consequences, checks and open step

There is also a quantitative statement for aperiodic words. Take a sequence of finite words whose heights and transverse rectangular side lengths tend to infinity. Repeat each word periodically to define its comparison rate. For one closed box, the log count per vertex differs from that rate by $O(1/a+1/b+1/H)$ uniformly in the word: tile a multiple by the given box and cut and reglue its boundary wires, using §2. Thus the inequalities carry over up to a vanishing error, with the empirical fraction of changes. Under strict endpoint inequality, convergence to the top rate is equivalent to vanishing density of equal-letter joins. Convergence to the bottom rate is equivalent to vanishing density of changes.

The test on a single four-layer torus cannot bypass the free-law step. [The six-slot example](normality.md) has distinct four-layer counts but equal cylinder rates. The endpoint question now admits another witness: **any** two one-sided stacks with different finite free-face marginals prove strictness. In particular the two half-stacks can be alternating rather than cubic. In searching with finite prisms one must bound the remaining deficits from §3 before inferring a difference.

The finite tests in [the accompanying program](../scripts/stacking_rigidity.py) check conjugation, cutting, finite path flips, and the signed insertion and conditional mean identities on a small torus. They do not check the infinite-volume proof. No numerical positive value for either unknown cost has been inferred.

## 9. A necessary and sufficient finite-height criterion

Keep the notation $A=KK^\top$, $B=K^\top K$. Define, with $m$ fixed before the transverse limit,
$$
D_m=\lim_Q\frac1N\log\frac{\operatorname{tr}(A^{2m})}{\operatorname{tr}(A^mB^m)},
\qquad
E_m=\lim_Q\frac1N\log\frac{\operatorname{tr}(A^{2m})}{\|A\|_2^{2m}} .
$$
These limits exist by horizontal tiling and §2. Both are nonnegative, by Cauchy–Schwarz and positivity of the spectrum, respectively.

**Corollary.** The following are equivalent.

* $s(h)>s(c)$.
* $\liminf_{m\to\infty}D_m>0$.
* $D_m>E_m$ for every sufficiently large integer $m$.
* $D_m>E_m$ for at least one power of two $m$.

For the first implication, the two alternating free laws differ by §5. In the closed product $A^mB^m$, look at the join from the last letter of the first block to the first of the second. It is a $--$ join. Reading from it into the two sides gives opposite alternating prefixes of length $2m$. The open-window test of §4 therefore has an absolute mean bounded below by a fixed $\eta>0$ for all sufficiently large $m$ and transverse sides. This uniformity uses only a fixed pair of prisms from §3, first choosing the free window large and then the thickness large. Pack $r\ge\beta N$ copies on this single seam. The perturbed trace, with insertion matrix $U$ on the seam, satisfies
$$
\operatorname{tr}(A^m U B^m)
\le \|A^m\|_F\|B^m\|_F\|U\|_2
\le \operatorname{tr}(A^{2m})\,\exp(rt^2\|C\|_2^2/2).
$$
The conjugation in §4 allows the same estimate in either normalization, taking $U$ in the corresponding basis. Jensen gives the same lower bound on its log gain as before. Choosing a fixed small $|t|$ proves a positive lower bound for $D_m$ independent of large $m$. This compares the two traces directly, without a volume error.

We prove $E_m\to0$ just below. This gives the next implication, and the third implies the fourth. Finally for positive semidefinite $X,Y$,
$\|XY\|_2^2=\rho(YX^2Y)=\rho(X^2Y^2)\le\|X^2Y^2\|_2$.
Start at $X=A^{1/2},Y=B^{1/2}$, where $\|XY\|_2=\|K^2\|_2$ by singular value decomposition. For powers of two repeated squaring gives
$$
\rho(K)^{4m}\le \|K^2\|_2^{2m}
\le \|A^{m/2}B^{m/2}\|_F^2
=\operatorname{tr}(A^m B^m).
$$
Hence $s(h)-s(c)\ge(D_m-E_m)/(8m)$. This finishes the equivalence once the error estimate is proved.

### Why the spectral correction tends to zero

We specialize the two-replica face exchange from the free-face manuscript and give the finite argument here. Write $Z=\operatorname{tr}(A^{2m})$ and $Z'=\operatorname{tr}(A^{4m})$. Then
$$
0\le\log\frac Z{\|A\|_2^{2m}}\le\log\frac{Z^2}{Z'}
$$
by summing the eigenvalue powers. The right side compares two separately closed identical slabs of height $H=4m$ with the same slabs closed crosswise. Only the partners of the bottom stubs are exchanged.

Soften all $2N$ closing wires, assigning weight 1 to a match and $\gamma\in(0,1)$ to a mismatch. Each log count increases by at most $2N\log(1+\gamma)$. Indeed at fixed ordinary pairings a circuit using $b$ soft wires gets direction sum $(1+\gamma)^b+(1-\gamma)^b$, since mismatches must have even parity. Divide by the original factor 2. The number of compatible decorations of an orientation is unchanged.

Superpose the two open slabs. Label each edge and stub by disagreement of its two arrows. In the first slab both label classes are balanced at each vertex. Pair within labels, matching incoming to outgoing, and retain the first slab's path and circuit directions. The second orientation follows by reversing label one. Correct the weight by $2^{-k}$, with $k$ the number of vertices of monochromatic label, since each such vertex allows two compatible pairings and all others one. Include the soft wire factors as above.

Reverse every label-one path touching the bottom. This involution exchanges the bottom bits of the two copies, and changes top bits only at the ends of label-one through paths. If their number is $J$, at most $2J$ soft wire factors fail to match after switching closure. The ratio of new and old weights is at least $\gamma^{2J}$. Thus
$$
\log(Z^2/Z')\le 2N\log(1+\gamma)+2|\log\gamma|\,\mathbb E_{\rm sep,\gamma} J
$$
by Jensen, using the separately closed soft ensemble on the right.

For fixed $\gamma$ the expected through density vanishes. Here are details to ensure uniformity in the transverse size. Conditional on exterior labels and pairings, any compatible filling of an interior region of $b$ vertices has probability at least $(96\gamma^{-8})^{-b}$. There are at most $2^{2b}3^b$ fillings as only internal edge labels and local pairings are free. At most $2b$ paths or circuits visit the region, and hence at most $4b$ terminal positions in the overlay are affected. Those positions are determined by following exterior pairings to the region. In the two copies their incident soft weights vary by at most a factor $\gamma^{-8b}$. The direction sums vary by at most $2^{2b}$ after fixing unaffected directions and the correction by $2^b$. Multiplying the bounds gives the claim.

Repeat the through-path tiling argument of §3 on the torus, now using label-one tails and cuts $z=3,\ldots,H-1$. For each tile with two such tails fixed from above, join their lower endpoints along a simple within-tile path in layer $z$. Take the tile with a one-cell halo in layers $z,z-1$ as the region, of size at most $b_R=4(R+2)^2$. Prescribe label one along the path. Removing its edges leaves the induced region connected: the lower layer is intact, every upper $U$ has a downward edge, and each upper $V$ on the path retains a horizontal edge to a $U$ in the halo or tile. Off-path sites remain connected by the same-cell edges. The remaining parity demands sum to an even number, so solve them on a spanning tree. Pair along the path including the two prescribed cut stubs. All remaining half-edges at path vertices admit equal-label pairing by parity. This constructs a compatible filling of conditional probability at least $(96\gamma^{-8})^{-b_R}$. The choice of endpoints was measurable from above, outside this region. Count each resulting top-to-top path by the unique tile and height of its lowest visits. As in §3,
$$
\frac{\mathbb E_{\rm sep,\gamma} J}{N}
\le \frac4{R^2}+
\frac{R^2(96\gamma^{-8})^{b_R}}{2(H-3)}
$$
for transverse sides larger than $R+2$. Take transverse limits, then $H\to\infty$ at fixed $R,\gamma$, then $R\to\infty$, finally $\gamma\downarrow0$. This proves $E_m\to0$.

### A test involving only fixed heights

In fact the spectral norm can be removed from the condition. Put
$$
b_j=\lim_Q N^{-1}\log\operatorname{tr}(A^j),
\qquad c_m=\lim_Q N^{-1}\log\operatorname{tr}(A^m B^m).
$$
Then
$$
s(h)>s(c)\quad\Longleftrightarrow\quad
\exists\,m\in\{1,2,4,\ldots\},\ j\ge2:
\quad c_m < 2m(b_j-b_{j-1}) .
$$
Indeed $b_j$ is convex in integer $j$ by Cauchy–Schwarz and
$0\le b_j-4j s(h)\le\log 2$ by the dimension bound. Its successive differences increase to $4s(h)$. For fixed $m$ the strict inequality $D_m>E_m$ is exactly $c_m<8ms(h)$, proving the assertion. A successful pair gives the explicit lower bound $[2m(b_j-b_{j-1})-c_m]/(8m)$.

The criterion concerns **infinite transverse planes** at fixed heights. Each of its three rates can be enclosed by an elementary rectangular tiling bound. A height-$H$ word closed on an $a\times b$ torus has per-slot log count within $H(1/a+1/b)\log 2$ of its planar limit, by cutting the horizontal intertile wires and rejoining them in either pattern. Thus every strictly successful pair admits a finite integer certificate in principle. No such pair for the infinite plane is claimed here.

## 10. A one-parameter test and a finite integer certificate

There is no need to tune the second height separately. For dyadic $m\ge2$ set
$$
G_m=2b_{2m}-2b_m-c_m=D_m+E_m-2E_{m/2}.
$$
By comparing the two traces termwise in the eigenbasis of $A$, $b_{2m}-b_m\le4ms(h)$. Thus $s(h)-s(c)\ge G_m/(8m)$. If the bulk gap is positive, §9 gives $\liminf G_m>0$ along the dyadic sequence. Consequently strict inequality holds **if and only if some $G_m>0$**, and in that case all sufficiently large dyadic indices succeed.

Here is a version entirely in integers. For a rectangular transverse torus $Q$ of sides $a,b$ let
$$
Z_m(Q)=\operatorname{tr}(A^{2m}),\qquad W_m(Q)=\operatorname{tr}(A^mB^m).
$$
All slots at the ends are joined without translation. Then
$$
s(h)>s(c)\quad\Longleftrightarrow\quad
\exists\,a,b\ge 3,\ m=2^k,\ k\ge1:\quad
Z_m(Q)^2>2^{16m(a+b)} Z_{m/2}(Q)^2 W_m(Q).
$$
Indeed the three heights are $4m,2m,4m$ with absolute coefficients $2,2,1$. The log error per slot in $G_m$ is at most $16m(1/a+1/b)\log 2$ by the last tiling estimate. The displayed inequality more than pays this error. Conversely if $G_m>0$, fix that $m$ and take sufficiently large sides. A passing certificate would prove a bulk gap of at least the log of the ratio of the displayed sides divided by $8mab$.

This equivalence is a reduction, not an efficient search bound. It does not give an upper bound on a successful $m,a,b$, or finite termination in the case of equality. In particular, a raw finite-torus ratio above one without the boundary penalty cannot be used as a bulk certificate.

### Numerical controls with exact signs

Run from the project root with Python 3.10+ and NumPy. The second run optionally uses gmpy2.

~~~sh
python3 scripts/stacking_rigidity.py
python3 scripts/normality_moments.py --ten
python3 scripts/stacking_certificate.py 3 3 2
cd lean
lake build IceEntropy.StackingRigidity
~~~

The [third script](../scripts/stacking_certificate.py) implements the full boundary penalty for rectangular sections. At $a=b=3,m=2$ it correctly reports an inconclusive result. [The Lean module](../lean/IceEntropy/StackingRigidity.lean) formalizes the cyclic spectral-radius identity and the dyadic operator-norm estimate, leaving the graphical and limit arguments as written proofs.

The first script compares all 16,384 entries of a seven-slot transfer under the local change of basis. At height three it finds 14 nonzero even-spin tests, a control for the sign of the skew insertion. It also checks the two-layer trial identity with nonstationary exterior vectors, for which the same one-sided contraction applies, and the cancellation within each two-point orbit.

The [second script](../scripts/normality_moments.py) uses the periods $(a,0),(k,b)$ and offsets $0,e_1,e_1+e_2$ of the cylinder study. On the ten-slot torus $(a,b,k)=(5,2,3)$, the finite analogue of $G_{32}$ is negative (about $-0.00011314049$). The finite analogue of $G_{64}$ is positive (lower bound about $6.70\times10^{-7}$). For the last step, if $\ell\le\lambda_{\max}(A)\le u$ are the certified rational bounds, use
$$
\frac{Z_{2k}^2}{Z_k^2 W_{2k}}\ \ge\
\frac{\ell^{8k}}{Z_k^2 u^{2k} W_k}.
$$
Here $A^{2k}\preceq u^k A^k$ and likewise for $B$, so trace monotonicity against a positive semidefinite factor proves the bound on $W_{2k}$. The code uses exact arithmetic for signs and rounded decimals only for presentation. The equal-entropy six-slot cylinder gives no false positive. These small tilted or narrow tori are control experiments only.
