# Research notes

These notes trace the derivations, specify the inputs and boundary conditions for finite calculations, and record the remaining mathematical questions. Entropies are per original vertex in units of $k_B$.

## Strict separation in three dimensions

**15 December 2026.** The [current paper](output/pdf/ice-entropy-lean.pdf) proves the strict Ic–Ih comparison for the equal-weight periodic model. The proof assumes equal bulk entropies and derives a contradiction by comparing boundary values on finite meshes at two horizontal scales. In Section 5 the exterior grows first at fixed window size. Under the equality assumption the difference between the normalized log moments on the two faces tends to zero. The bounds in (5.9) then allow the window to grow.

The [Lean theorem](lean/IceEntropy/StrictEntropy.lean) starts from the [finite network counts](lean/IceEntropy/NetworkCount.lean) and has no variational hypotheses. [Appendix C](paper/arxiv/verification.tex) relates the paper to the formal proof. The [verification guide](lean/README.md) gives the replay commands.

**14 December 2026.** The [revised manuscript](paper/ice-gap.pdf) gives a proposed proof of $s_{\rm Ih}>s_{\rm Ic}$ in the equal-weight ice-rule model, with $s=\log w$ per molecule. The [standalone source](paper/ice-gap.tex) includes all seven parts of the proof and the optional supplements. This AI-generated draft has not undergone peer review or complete formal verification. Entries below describe what was known at the date of each investigation.

### Reading the proof

The following guide uses the section labels of the [14 December draft](paper/ice-gap.pdf).

1. **Fix the window first.** If both endpoint rates agree, the weak bounds make every periodic word a maximizer. A skew-symmetric insertion would exploit any persistent difference between the two exposed marginals at linear order, while its norm costs only quadratic order. The exterior may still couple the marginals. See SR through §2.1.
2. **Recover the surface cost.** PF and FLD establish strict concavity along interior chords and the block counting estimates. SA (6) requires the available depth in rescaled units to diverge at each fixed $R$. A free top at fixed depth gives a counterexample even for a constant potential. SA §3.1 takes $N^2$ layers on each side of the window, so the rescaled depth is $N$. Choose $R$, then $N$, and hold the window, word and test fixed while enlarging the surrounding torus. Equality forces the same continuum surface action for each stacking.
3. **Test the sign.** DF supplies the saturated honeycomb law. PC uses a slow step to find a positive nonsaturated mean and an inserted segment of slope $1/4$ to force a strictly positive transverse current averaged over sufficiently thin slabs. TR reverses a slab and tests one optimizer in the other problem. Common surface actions would force a nonpositive current along a sequence of slab thicknesses tending to zero.
4. **Return to periodic words.** The contradiction gives the strict order. SR §2 bounds the absolute difference in entropy per vertex by $(\log 2)d/2$, where $d$ is the fraction of joins in a common period at which exactly one word changes sign. This halves the earlier upper bound at the cubic endpoint. SR §§3–7 give uniqueness and the positive lower bounds in terms of fault density. The fixed-width calculation in CG has a different normalization and supplies no numerical bound for the bulk gap.

The guide on page 2 gives the dependencies. The main comparison uses no numerical extrapolation. To check the optional calculations independently, copy either Python block from Appendix A into a file and run it with Python 3.10 or newer, with assertions enabled. The first prints 2318090. The second verifies the finite inequalities, checks the two four-layer counts in CG §3 and prints the two counts at height twelve. Neither program verifies the analytic argument.

## 8–9 November — Layer transfer and fixed cross-sections

Close the stack by identifying transverse slots with matching labels. Each cell in a layer has two vertices, $U$ and $V$. For each offset $d\in\{0,e_1,e_2\}$, an in-layer bond joins $V(q)$ to $U(q+d)$. Summing the selected-edge degrees on each side shows that the face masks have equal Hamming weight, so the transfer matrix $K$ decomposes into flux blocks. Each block has positive diagonal entries. The directed graph of single occupied-slot moves along the offsets is weakly connected and has equal in-degree and out-degree at every mask. Thus each flux block is primitive. At even height $L$, the closed Ic and Ih counts are $\operatorname{tr}(K^L)$ and $\operatorname{tr}((KK^{\mathsf T})^{L/2})$. At fixed cross-section, the entropy difference per vertex is $\log(\|K\|_2/\rho(K))/(2|Q|)$.

Averaging the nonnegative Perron vectors of $K$ and $K^{\mathsf T}K$ over translations shows that the translation-invariant subspace retains the spectral radius and the Euclidean operator norm. Inversion conjugates $K$ to $K^{\mathsf T}$. A mask with at most two ones or at most two zeros is mapped by inversion to a translate of itself. In those blocks the spectral radius equals the operator norm.

The exact comparisons use the orbit row-sum matrix $T$ and the diagonal matrix $D$ of orbit sizes. Equality in a finite block can be certified by $(DT-T^{\mathsf T}D)T^j\mathbf{1}=0$ for $0\le j<\dim T$. Positive integer trial vectors, rowwise Collatz–Wielandt bounds, and rational Rayleigh quotients give spectral bounds. Closed cylinders of widths $2\times2$ through $2\times5$ have equal entropies. Certified strict spectral gaps occur on $3\times3$, $2\times6$, $3\times4$, and $4\times3$. To obtain the physical three-dimensional comparison, take the height limit first and then enlarge the cross-section using local convergence.

An early approach used Perron-vector overlaps and hard seams to express the bulk gap as a surface exponent. The subsequent manuscript adopted the sufficient condition below. The review of that manuscript covered this implication. The earlier equivalence chain remains outside the scope of that review.

## 16–19 November — Free half-spaces and the physical endpoint

- **A, B, and E.** A compared finite-cylinder Perron face laws in floating point. B sampled free faces at transverse sizes $L=8$ to $32$ and heights $8$ to $128$. The four-port closure difference was about $7.9\times10^{-4}$. E examined the passage from finite prisms to the free face. At feasible sizes, the bound on paths escaping the finite region was larger than the signal.
- **C, F, and G4.** Pairing double counting gives $Z_{\rm col}=2^{|V|}Z_{\rm ice}$. Reflecting and gluing a balanced cubic layer law gives an Ih trial law that attains the cubic pressure. If a local color insertion at the seam gives a nonzero witness $\Delta$, replacing the conditional laws on disjoint pairs of layers with Gibbs conditionals raises the pressure. The relative entropy gain and Pinsker's inequality give the per-vertex lower bound $\Delta^2/(8D_0^2L_A^2)$. If all insertion differences vanish, transpose symmetry at the cut and window averages for hard caps imply equality of the two free-face arrow laws. Thus inversion asymmetry of the free-face law implies a strict bulk gap. G4 reviewed the argument lemma by lemma within the project. The finite four-port statistic and the color insertion $\Delta$ have separate definitions. [Conditional theorem](paper/free-face-criterion.pdf)
- **G1–G3.** Examined signed boundary estimates in restricted geometries, an independent tensor-network contraction, and color insertions on closed tori. The tensor truncation on the largest tested prism had yet to converge, and the torus signal can change sign with size. A uniform estimate for the physical three-dimensional boundary remains open.
- **G5.** Integer polynomial certificates show that the Nagle-deformed pressure gap increases strictly on $0<t<1$ for closed $2\times3$ tori of heights 2 and 4. Four successive bond rewirings at the physical endpoint and height 2 give $87546\to87174\to87042\to89202\to91710$. The initial decrease rules out a proof requiring a gain at every step of this sequence.
- **G7 and H.** Equal bulk entropies would imply that the balanced reflected Ih color trial law satisfies the Gibbs condition. At fixed cut color $b$, a finite-block filling $x$ has mass $c(b)w(x)$, with consistency on overlaps. H1 found a four-bit pattern excluding one family of candidate marginals. Another candidate passed all 17 matrix tests considered. In H2, the discrete difference at the fourth port increased the full top-cap error-to-signal ratio from about $0.58$ to $1.20$ at the tested position.

## 19–20 November — Ha series

| Checkpoint | Verified result and scope |
| --- | --- |
| Ha-1 and Ha-2 | Plaquette flips exclude the earlier family of short-period quotient lattices. Mixing in a skew-period marginal made all 17 Gram matrices positive definite. The four-port approach is paused pending a probe that cancels the specified endpoint contributions. |
| Ha-3 and Ha-4 | At the independent-pairing endpoint, length 16 is the first length at which the two lattices have different circuit densities, with $14/4782969$ additional circuits per vertex in Ih. In a 24-vertex box, optimal matching by circuit count recovers $84.6214\%$ of the loss under fixed pairing. At the physical endpoint, each pairing configuration carries a factor of two per circuit. |
| Ha-5 | Encoding recovery information as subsets of eligible slots gives a common representative set, an inverse map, and a weight formula. With zero exterior, the reversed six-cycle pocket has 730 fillings in Ic and 729 in Ih. Repeating a map that preserves the specified support classes incurs exponentially growing multiplicity. Lean checks the finite pocket and the general product obstruction. |
| Ha-6 and Ha-7 | At the specified two-bond cut, the exact local weights are $1\,185\,120$ for Ih and $1\,853\,280$ for Ic. Releasing the internal cut in the full $r=6$ box gives a ratio of about $1.000491978$, below the threshold for paying the common wall cost. The first longitudinal and transverse wall releases improve the ratio relative to two independent boxes by about $0.1055\%$ and $0.0649\%$, respectively. |
| Ha-8 | For a $3\times3$ column with zero side walls and $6m-2$ layers, $D_m\ge D_1(2003/2000)^{m-1}$ and $D_1>1$. Here $D_m$ is the ratio of the screened Ih count, with the designated weights halved, to the original Ic count under the same zero-boundary condition. Powers of nonnegative transfer matrices propagate the coordinatewise bounds on the initial column vector. |
| Ha-9 and Ha-10 | Walsh projection groups configurations by defects. Summing over the whole wall then counts newly closed circuits crossing it. In a $2\times3$ cylinder, removing the full straight wall changes the relative log count rate per two layers by at most $-\log(48313856/48270331)$. Keeping the same interior on a $2\times5$ cross-section gives a counterexample with a three-row wall. |
| Ha-11 | Draw two uniform orientations of a closed graph. On the edges where they differ, pair incoming and outgoing half-edges uniformly at each vertex. For a specified two-sheeted cover, the probability that every circuit has even twist parity is exactly $Z(\widetilde G)/Z(G)^2$. For the $2\times3\to2\times6$ transverse doubling, the Ih-to-Ic relative log probability rate per layer exceeds $292/25470687$. Alternating the two transverse doublings expresses the bulk gap as an absolutely convergent weighted series of relative log probabilities. The available tail bound after the first term leaves strict positivity unresolved. |

## 29 November — Stacking comparison and three-dimensional bounds

1. **Minimum over periodic stackings.** For an irreducible nonnegative matrix $A$, use the products $\pi_i=\ell_i r_i$ of normalized left and right Perron vectors as geometric mean weights. Perron normalization of $A$ and $A^{\mathsf T}$ gives stochastic matrices with the same stationary law. Weighted arithmetic–geometric mean gives the same expansion factor $\rho(A)$ for either matrix, so every word $W$ of length $L$ satisfies $\rho(W)\ge\rho(A)^L$. In the reducible case, restrict to an irreducible principal block attaining the spectral radius. Compare closed counts at fixed cross-sections, then use local convergence for bounded-degree Eulerian graphs to pass to three dimensions. The bound $\rho(W)\le\|K\|_2^L$ yields the hexagonal maximum.
2. **Lower bound from edge-simple closed trails.** Expand $2^X$ as the number of subsets of realized trails. The independence polynomial of the conflict graph, which joins trails sharing an original edge, supplies a lower bound. For distinct conflicting trails, the number of shared edges exceeds the number of shared turns by at least one. The edge and turn symmetries of the diamond lattice then give $\log(w_{\rm Ic}/(3/2))\ge A-B^2/6-D/2$. Two independent integer enumerations agreed on all 26 density entries through length 24, including trails that revisit vertices.
3. **Upper bounds from periodic quotients.** The count on a two-sheeted cover is at most the square of the base count. Doubling each full-rank period in turn converges locally to the physical lattice, so any periodic quotient gives an upper bound on the normalized count. A separate 21-bit integer frontier operator for each lattice satisfies $qTv\le bv$ on all $2^{21}$ states, giving the strict Ih and Ic upper bounds of $1.5134461$ and $1.5129971$, respectively. Two independent constructions give the same short-period counts.
4. **Eulerian graphs of varying degree.** Eliminate vertices by pairing their incident half-edges in increasing order of degree. A shortened cycle retains its maximum-degree factor. Jensen's inequality gives the weighted cycle lower bound for graphs with loops, parallel edges, or isolated vertices. Exact rational arithmetic was used to check 368 small multigraphs.
5. **Additional finite checks.** The finite Nagle log ratio on $2\times3$ has negative series coefficients. At height 2 the first two nonzero terms are $2t^4/27-4t^6/81$. At height 4 they are $10t^8/2187-88t^{10}/19683$. Both are consistent with a positive derivative on the interval. For the two six-slot quotients in Ha-1, a hidden-state representation using eight rotation orbits recovers the joint weight for each reflection choice at a fixed middle seam. Conditional on a zero middle seam, the indicators that the two endpoints are zero have covariance $36634883184639/465696400000000>0$. The conditional endpoint dependence therefore persists under the mixture.

The algorithms, certificate inequalities, and normalizations are given in the [stacking manuscript](paper/stacking-entropy.tex). For the November release, both trail enumerations, all integer frontier inequalities, and the small multigraph enumeration were rerun. Lean then covered finite algebra and the Ha certificates listed above. The manuscripts give the mathematical arguments for the global stacking theorem, the physical limits in the entropy bounds, and the free-face criterion. The bulk Ih–Ic equality question was still open on November 29.

## 2 December — Formal word sandwich, first-order criteria, and flux dependence

The December 2 results left the bulk Ih–Ic equality question open.

1. **Word sandwich in Lean.** Let $A$ be a nonnegative real square matrix with strictly positive vectors $r,\ell$ and $\rho>0$ such that $Ar=\rho r$ and $\ell^{\mathsf T}A=\rho\,\ell^{\mathsf T}$. Let $W$ be a product of $L$ factors, each $A$ or $A^{\mathsf T}$. Then $\rho$ is the spectral radius of $A$, and
$$\rho(A)^L=\rho(A^L)\le\rho(W),\qquad \rho(W)^2\le\rho(AA^{\mathsf T})^L .$$
The Lean statements are `IceWord.sandwich`, `IceWord.cubic_le_word`, `IceWord.spectralRadius_cubic`, and `IceWord.spectralRadius_toC_eq`, with `spectralRadius ℂ` from Mathlib. A version free of spectral theory is `IceWord.total_ge`: $\rho^{Lm}\le\sum_{i,j}(W^m)_{ij}$ for every $m$. The lower bound applies Jensen's inequality for the logarithm with weights $\pi_i=\ell_ir_i$ and passes to the spectral radius through Gelfand's formula for the row-sum norm. The upper bound uses submultiplicativity of the $C^*$ norm and needs no positivity. The proofs contain no `sorry` and depend only on `propext`, `Classical.choice`, and `Quot.sound`.
   Scope: the existence of positive Perron vectors is a hypothesis, since the Perron–Frobenius theorem is absent from the pinned Mathlib. Applying the theorem to an irreducible flux block that attains the spectral radius, and passing to three dimensions, remain arguments of the [stacking manuscript](paper/stacking-entropy.tex). The one-step inequality is of Friedland–Karlin type. The formalization is the contribution here, with no claim to a new matrix inequality.

2. **Real weights and a single-layer density criterion.** The Schatten–Hölder inequality $|\operatorname{tr}W|\le\operatorname{tr}(KK^{\mathsf T})^n$ holds for every real matrix $K$ and every word $W$ of length $2n$. Hence Ih dominates Ic for any real single-layer weight, with mirrored weights on alternate Ih layers. Let $f_h^N(\lambda)$ and $f_c^N(\lambda)$ be the per-vertex log partition functions with layer weight $e^{\lambda\Phi}$ for a real function $\Phi$ of a single layer. Both are convex in $\lambda$ and $f_h^N\ge f_c^N$, so for every real $\lambda$
$$f_h^N(0)-f_c^N(0)\ \ge\ \lambda\,\bigl[(f_c^N)'(0)-(f_h^N)'(\lambda)\bigr].$$
The right side compares the Ic density of $\Phi$ with its Ih density under tilt $\lambda$. If the bulk entropies are equal, every single-layer density of Ic lies between the Ih densities at tilts $-\lambda$ and $+\lambda$, for each $\lambda>0$.

3. **Defect cusp criterion.** In Nagle's even-subgraph representation $Z(t)=\sum_\Gamma t^{|\Gamma|}3^{-n_2(\Gamma)}$, with $t=1$ the ice point, complementation gives $Z(t)=t^{2N}Z(1/t)$. With $\tau=\log t$, the pressure $f$ is convex and $f(\tau)=2\tau+f(-\tau)$. Assume the thermodynamic limits $f_h,f_c$ exist near $\tau=0$ and set $\kappa_L=f_L'(0^+)-1\ge0$, half the jump of the edge density at the self-dual point. Then $s_h-s_c\ge\tau(\kappa_c-\kappa_h)-o(\tau)$ as $\tau\downarrow0$. Thus $\kappa_c>\kappa_h$ implies $s_h>s_c$, and equal entropies imply $\kappa_h\ge\kappa_c$. In arrow language $\kappa$ is the first-order response of the defect density to its fugacity. It vanishes in finite volume. The four known coefficients of the bulk pressure-gap series give $\sum kc_k\approx+4.7\times10^{-5}$ for the left derivative at $t=1$, the sign that corresponds to $\kappa_c>\kappa_h$. The tail of that series is uncontrolled, so the sign is unproved.

4. **Three shortcuts excluded on periodic cross-sections.** The layer matrix $K$ is singular on $2\times L$ for $L\le6$ and on $3\times3$, and every flux block is nonsingular on $3\times4$ (exact rational ranks). This rules out a local linear relation among rows of $K$ for any window that embeds injectively in the $3\times4$ torus. A function $G$ of the seven-site hexagonal window whose translation sum $g$ satisfies $(K^{\mathsf T}-K)g\ge0$ entrywise exists on the $3\times4$ half-flux block and fails to exist on $4\times4$ and $3\times6$ (floating-point linear programs). With $r,\ell$ the right and left Perron vectors, $\max_j|\log(r_j/\ell_j)|$ on the half-flux block is $0.014$, $0.020$, and $0.068$ on $3\times4$, $4\times4$, and $3\times6$, so atypical cuts show an asymmetry of a few percent at most. The same computations give $\|K\|/\rho\ge\mathbb E[e^{(f(X_0)-f(X_1))/2}]\ge1$ for $f=\log(r/\ell)$ and consecutive cuts $X_0,X_1$ of the stationary cubic chain, by the Rayleigh quotient at $\sqrt{\pi}$. Numerically the logarithm of the middle term is about half of $\log(\|K\|/\rho)$.

5. **Flux dependence of the gap.** At the ice point reflection positivity holds in each $c$-axis flux block. With $x=(m-|Q|/2)/|Q|$ for the block of flux $m$, the per-vertex gap $\delta(x)=\log(\|K_m\|/\rho(K_m))/(2|Q|)$ is

| Cross-section | $x=0$ | Smallest nonzero $\lvert x\rvert$ | Next $\lvert x\rvert$ | $(\delta-\delta_0)/x^2$ |
| --- | ---: | ---: | ---: | ---: |
| $3\times3$ | no such block | $4.35\times10^{-6}$ at $1/18$ | $1.94\times10^{-5}$ at $1/6$ | — |
| $3\times4$ | $2.73\times10^{-7}$ | $8.59\times10^{-6}$ at $1/12$ | $2.18\times10^{-5}$ at $1/6$ | $1.20\times10^{-3}$, $7.8\times10^{-4}$ |
| $4\times4$ | $3.27\times10^{-7}$ | $5.17\times10^{-6}$ at $1/16$ | $1.63\times10^{-5}$ at $1/8$ | $1.24\times10^{-3}$, $1.02\times10^{-3}$ |
| $3\times6$ | $1.05\times10^{-6}$ | $5.21\times10^{-6}$ at $1/18$ | — | $1.35\times10^{-3}$ |

   For small $|x|$, $\delta(x)\approx\delta_0+1.2\times10^{-3}x^2$. Writing $s_L(x)=s_L(0)-\tfrac12K_Lx^2$, this corresponds to a $c$-axis flux stiffness $K_c\approx1.30$ with $K_c-K_h\approx2.5\times10^{-3}$. The gaps on odd-area cross-sections, which have no zero-flux block, are therefore dominated by the flux term. Blockwise reflection positivity requires $K_c\ge K_h$ when $\delta_0=0$, so the observed sign is consistent with either answer to the bulk question. At saturation $|x|=1/2$ both lattices reduce to independent honeycomb dimer layers and the gap vanishes exactly.

6. **Cylinders at $t<1$.** A matrix-free layer operator with vertex weights $1+2t/3+t^2$, $1-t^2$, $(1-t)^2$ by number of selected edges reproduces the known ice-point spectra on $3\times3$, $4\times3$, and $4\times4$. The per-vertex gap $\Delta_Q(t)\times10^6$ is

| $t$ | $3\times3$ | $4\times3$ | $5\times3$ | $4\times4$ |
| ---: | ---: | ---: | ---: | ---: |
| 1.000 | 4.352 | 0.273 | 2.147 | 0.327 |
| 0.995 | 3.932 | 1.930 | 2.395 | 1.792 |
| 0.990 | 3.754 | 2.604 | 2.641 | 2.139 |
| 0.980 | 3.460 | 2.754 | 2.659 | 2.197 |
| 0.950 | 2.364 | 1.993 | 1.906 | 1.593 |
| 0.900 | 1.062 | 0.909 | 0.869 | 0.728 |

   Even-area cross-sections show a sharp dip at $t=1$. For $t<1$ defects mix the flux blocks and add about $\tfrac12(K_c-K_h)\langle x^2\rangle$ to the gap. The excess of the plateau over $\delta_0$, multiplied by $|Q|$, is $3.0\times10^{-5}$ on both $4\times3$ and $4\times4$, so it scales as $1/|Q|$ and disappears in three dimensions. On a cylinder the defects are confined and $\Delta_Q$ is smooth at $t=1$. These data therefore leave the sign of $\kappa_c-\kappa_h$ undetermined, and the plateau values are no estimate of the bulk gap.

7. **Size dependence of the zero-flux gap.** Exact enumeration on this machine reaches 20 cells. Cross-sections are quotients of the triangular lattice by sublattices of index $N$, given by periods $(n_1,0)$ and $(k,n_2)$ and identified under the twelve point symmetries. All 22 inequivalent tori with $12\le N\le20$ even and shortest period $|v|^2\ge7$ were computed, where $|(x,y)|^2=x^2+y^2-xy$. The most isotropic torus at each $N$ gives

| $N$ | Torus $(n_1,n_2,k)$ | Two shortest $\lvert v\rvert^2$ | $\delta_0$ | $K_c$ | $K_c-K_h$ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 12 | $(6,2,4)$ | 12, 12 | $0.81\times10^{-7}$ | 1.2916 | $2.16\times10^{-3}$ |
| 14 | $(7,2,4)$ | 12, 13 | $2.18\times10^{-7}$ | 1.2989 | $2.26\times10^{-3}$ |
| 16 | $(4,4,0)$ | 16, 16 | $3.27\times10^{-7}$ | 1.3052 | $2.48\times10^{-3}$ |
| 18 | $(6,3,4)$ | 13, 19 | $4.70\times10^{-7}$ | 1.3082 | $2.41\times10^{-3}$ |
| 20 | $(4,5,0)$ | 16, 21 | $5.53\times10^{-7}$ | 1.3121 | $2.53\times10^{-3}$ |

   On near-isotropic tori $\delta_0$ grows by about $1.2\times10^{-7}$ per two cells. At fixed area a more elongated torus has a larger $\delta_0$, up to $1.26\times10^{-6}$ for $(10,2,3)$ at $N=20$. The stiffness difference stays between $2.0$ and $2.7\times10^{-3}$ over all 22 tori.

8. **Local potential and Monte Carlo extrapolation.** On every torus $\delta_0=\operatorname{Var}_\pi(f)/(4N)$ holds to within $0.3\%$, with $f=\log(r/\ell)$ and $\pi=\ell r$ the cubic cut law. A $\pi$-weighted least-squares fit of $f$ to the inversion-odd part of the pattern counts on the seven-site hexagonal window explains $92\%$ of the variance on $(6,3,4)$, $86\%$ on $(4,5,0)$, and $87\%$ on $(4,4,0)$. The 20-cell potential applied to the 18-cell torus leaves $12\%$ unexplained, against $8\%$ for the 18-cell fit itself. The 16-cell potential differs more. Four-spin terms of range three raise the explained fraction to $99\%$ on a single torus and fail on transfer, with error above $100\%$, so tori of linear size 4 to 5 leave that range unresolved. A short-directed-loop Monte Carlo for Ic on $L\times L\times L_z$ at zero $c$-axis flux then measures $\langle S^2\rangle/(4N)$ for the sum $S$ of the fitted potential over a cut. It reproduces the exact value on two small tori: $4.2973\times10^{-7}$ against $4.304(6)\times10^{-7}$ on $(6,3,4)$, and $3.5893\times10^{-7}$ against $3.583(12)\times10^{-7}$ on $(4,4,0)$. The values $\langle S^2\rangle/(4N)\times10^{7}$ are

| Cross-section | 18-cell potential | 20-cell potential |
| --- | ---: | ---: |
| $4\times4$ | 3.90 | 3.58 |
| $6\times6$ | 6.17 | 5.92 |
| $8\times8$ | 6.36 | 6.12 |
| $12\times12$ | 6.45 | 6.18 |
| $16\times16$ | 6.47 | 6.20 |
| $24\times24$ | 6.43 | 6.22 |

   Statistical errors are 1 to 3 in the last digit, and heights 24, 32, and 48 agree. The short-range part saturates from $6\times6$ on, near $6.3\times10^{-7}$. The growth of $\delta_0$ between 12 and 20 cells therefore reflects the suppression of cut-pattern fluctuations on small tori. Between $8\%$ and $14\%$ of the variance at the fitted sizes comes from longer-range structure whose large-volume contribution is undetermined. If it scales like the short-range part, the bulk gap is about $7\times10^{-7}$ per vertex. This is a rough numerical estimate without an error analysis. It is compatible with the tensor-network value $3(15)\times10^{-7}$ of Xu, Lin, and Zhang and lies well below the four-term truncation $3.05\times10^{-6}$ of the bulk series at $t=1$.

Items 4 to 8 are floating-point results except for the ranks and the integer layer counts. They use ARPACK, power iteration, linear programming, and Monte Carlo sampling. The $\rho$ and $\|K\|$ values agree to all printed digits with the independent finite-cylinder computation of 16 November.

## 12 December 2026. Fixed height and fixed cross-sections

[Strict nonnormality per site](paper/normality.md) proves a strict infinite-plane separation for the four-layer fidelity of Xu, Lin and Zhang. Its proof uses a saturated lateral cut and the conditional law of a circuit pairing. It gives no positive lower bound on the bulk gap.

### Testing thicker slabs

Write $A=KK^\top,B=K^\top K$ and let $N$ count transverse cells. Define

$$
D_m=N^{-1}\log\frac{\operatorname{tr}(A^{2m})}{\operatorname{tr}(A^mB^m)},\qquad
E_m=N^{-1}\log\frac{\operatorname{tr}(A^{2m})}{\|A\|_2^{2m}} .
$$

For $m$ a power of two the per-vertex cylinder gap is at least $(D_m-E_m)/(8m)$. Indeed for positive semidefinite $X,Y$ one has $\|XY\|_2^2=\rho(X^2Y^2)\le\|X^2Y^2\|_2$. Start with $A^{1/2},B^{1/2}$, whose product has norm $\|K^2\|_2$ by singular value decomposition. Repeated squaring gives $\rho(K)^{4m}\le\|A^{m/2}B^{m/2}\|_F^2=\operatorname{tr}(A^mB^m)$. A positive lower limit for $D_m-E_m$ at a fixed $m$ would imply a strict bulk gap.

[The diagnostic](scripts/normality_moments.py) uses integer powers and rational Collatz–Wielandt bounds on all flux blocks. On the ten-cell torus $(5,2,3)$ the sign is negative through $m=16$ and positive at $m=32$ with $D_m-E_m$ about $7.03\times10^{-7}$. On $(2,3,0)$, inversion fixes every power of the layer applied to the all-ones vector, as checked through each block dimension and then by Cayley–Hamilton. Since inversion intertwines the transpose, the norm and spectral radius agree. The [bulk criterion](paper/stacking-rigidity.md#9-a-necessary-and-sufficient-finite-height-criterion) now shows that some fixed thickness suffices if the bulk gap is positive. The required thickness and transverse dimensions remain unknown.

### Equality on narrow cylinders

For this subsection the periods are $(n_1,0),(k,n_2)$ and $D=\{0,e_1,e_1+e_2\}$. If a pair of cell permutations $s,t$ satisfies $s(p+D)=t(p)+D$, then $K[sa,tb]=K[a,b]$. Iterate the map $s\mapsto t$ as long as it is defined, assuming distinct neighborhoods. Permutations admitting arbitrarily many iterates preserve $K^j\mathbf1$ for all $j$. Hence they fix the right Perron vector in a primitive flux block. Complementation does too at half flux. If every cut can reach its inversion by these symmetries then the left and right Perron vectors coincide, proving equality of spectral radius and norm.

On width two, swapping the two cells in a row induces a swap in the preceding row. The invariant cut is a cyclic word of row occupancies 0, 1, 2. At half flux through length five, reversal is equivalent to rotation and possibly complementation. The converse chirality test remains conjectural. Across 166 tested flux blocks on 43 tori of 6 to 16 cells, the symmetry test gives 41 equalities and the other 125 have strict integer certificates. The width-two reduction yields a nineteen-vertex model. Its floating-point total half-flux log gap grows from about $1.15\times10^{-5}$ at length 6 to $2.42\times10^{-4}$ at length 16. This does not establish superadditivity or a positive gap per site.

Run the symmetry and width-two checks on Linux with Python, NumPy, SciPy and an OpenMP C++ compiler. The full block scan takes considerably longer than the six-cell sample.

~~~sh
w=$(mktemp -d)
g++ -O3 -fopenmp scripts/word_sandwich/torus_gap.cpp -o "$w/torus_gap"
bash scripts/equality_cases/verify_blocks.sh 6 6 "$w/torus_gap" "$w"
# Replace the second 6 by 16 for the full scan.
python3 scripts/equality_cases/v19_weights.py
g++ -O3 -fopenmp -shared -fPIC scripts/equality_cases/v19.cpp -o "$w/libv19.so"
python3 scripts/equality_cases/v19_gap.py "$w/libv19.so" 6 7 8
~~~

## Bulk extrema and the three-count test

**12 December 2026.** Let $a(w)$ be the fraction of sign changes in a cyclic stacking word. The [rigidity theorem](paper/stacking-rigidity.md#1-statement) shows that if the endpoint entropies differ, there are positive constants $u,v$ independent of the period such that

$$
s(w)-s_c\ge u\,a(w),\qquad
s_h-s(w)\ge v\,(1-a(w)).
$$

One can take $v=s_h-s(++--)$, where the four-layer unit repeats indefinitely. In particular, one nonalternating maximizer would force equality for all periodic stackings. This uses a local skew insertion at positive density, equality of the outward free laws at each maximizing seam, and propagation of that equality through successive layers.

For a rectangular section of sides $a,b$ in the basis with offsets $0,e_1,e_2$, put $Z_m=\operatorname{tr}(A^{2m})$ and $W_m=\operatorname{tr}(A^mB^m)$. Strict bulk inequality holds if and only if some integers $a,b\ge3$ and some power of two $m\ge2$ satisfy

$$
Z_m^2>2^{16m(a+b)}Z_{m/2}^2 W_m.
$$

The exponent covers the horizontal tiling error in all three counts. The [rectangle checker](scripts/stacking_certificate.py) includes this penalty. The test at $a=b=3,m=2$ is inconclusive. It needs 192 bits of boundary allowance and its uncorrected log margin per slot is already negative.

The [moment diagnostic](scripts/normality_moments.py) uses a separate convention for tilted cylinders. On the ten-slot $(5,2,3)$ cylinder the raw three-count log margin per slot is negative at $m=32$ and has a positive lower bound of about $6.70\times10^{-7}$ at $m=64$. This test differs from the earlier $D_m-E_m$ test because it replaces the spectral norm with another trace. Neither sign on that cylinder establishes the three-dimensional result.

Two open tasks are to bound the combined boundary error in the ratio more sharply and to distinguish finite free-face marginals of any two half-stacks with a rigorous bound on the unobserved exterior. Either a passing rectangle or a certified difference of the limiting free laws would settle strictness.
