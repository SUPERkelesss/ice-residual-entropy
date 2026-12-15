# Proton configurational residual entropy of ice I

**Strict separation of proton configurational entropies in cubic and hexagonal ice**

Hanshen Chen · Peking University · 15 December 2026

[Paper (PDF)](output/pdf/ice-entropy-lean.pdf) · [LaTeX](paper/arxiv/main.tex) · [Source archive (ZIP)](output/arxiv/ice-entropy-lean.zip) · [Main theorem](lean/IceEntropy/StrictEntropy.lean) · [Verification guide](lean/README.md) · [Research notes](RESEARCH.md#strict-separation-in-three-dimensions)

In the ideal ice-rule model each oxygen has two incoming and two outgoing arrows. All legal orientations have equal weight. Let $Z(G)$ count them and set $w=\lim Z(G)^{1/|V(G)|}$ as all three dimensions grow. The configurational residual entropy per molecule is $k_B\log w$.

For cubic and hexagonal ice, the Lean development proves

$$
s_{\mathrm{Ic}} < s_{\mathrm{Ih}},\qquad w_{\mathrm{Ic}} < w_{\mathrm{Ih}}.
$$

The theorem [`IceEntropy.ThermodynamicLimit.sIc_lt_sIh`](lean/IceEntropy/StrictEntropy.lean) has no hypotheses. Both constants come from legal orientation counts on the periodic networks, with independent growth of all three dimensions. [The finite-box corollary](lean/IceEntropy/CountGap.lean) proves exponential separation at equal numbers of molecules for sufficiently large boxes. The proof gives no numerical lower bound on the entropy gap.

**Scope of verification.** The paper follows the discrete surface comparison and two-scale localization used in Lean. Appendix C maps the argument to the [formal proof at revision 07fa15c](https://github.com/SUPERkelesss/ice-residual-entropy/tree/07fa15cf512660824729f68a2a1a94a0a36e2d03/lean) and explains where the mathematical exposition uses different arguments. The paper describes the role of AI agents in developing the arguments, formalizing the proof and preparing the manuscript.

The [14 December draft](paper/ice-gap.pdf) predates the formal proof and develops a different surface-limit argument. Its additional results on uniqueness of extremizers and stacking fault density lie outside the formalized comparison.

[Chen and Ran, §5](https://arxiv.org/html/2608.07613v2#S5) discuss the equality and uniqueness questions. [Xu, Lin and Zhang](https://doi.org/10.1103/3myh-6pdf) report numerical evidence consistent with equality. The manuscript addresses the exact order and makes no claim about the accuracy of their estimates.

## Earlier bounds and finite tests

For any periodic uniform-registry stacking $\sigma$, the [earlier bounds](paper/stacking-entropy.pdf) give

$$
1.50645556 < w_{\mathrm{Ic}}\leq w_\sigma\leq w_{\mathrm{Ih}}<1.5134461,
\qquad w_{\mathrm{Ic}}<1.5129971 .
$$

The [earlier rigidity theorem](paper/stacking-rigidity.md) establishes a dichotomy. Either all periodic stackings tie, or the two extrema are unique up to symmetry. The strict Ic–Ih comparison excludes the first case.

| Geometry | Result |
| --- | --- |
| Four layers closed once, with the transverse plane growing | [Alternation strictly beats every nonalternating word.](paper/normality.md) |
| A four-layer unit repeated in three dimensions | The repeated $++--$ word ties Ih exactly when Ic ties Ih. The strict comparison excludes the tie. |
| A finite rectangle with the boundary cost included | [Three integer counts](paper/stacking-rigidity.md#10-a-one-parameter-test-and-a-finite-integer-certificate) give a necessary and sufficient existence criterion for a positive bulk gap. No passing rectangle has been found. |

## Research history

| Date | Proof and verification milestones |
| --- | --- |
| 8–9 November | Defined the ice rules and layer transfer. Proved primitivity of flux blocks, reduction by translation orbits, and equality of the spectral radius and operator norm in low-flux blocks. Certified both equality and strict spectral gaps on fixed cross-sections. |
| 16–19 November | Proved that local inversion asymmetry of the free cubic half-space law implies a strict bulk entropy gap in favor of Ih. Completed a lemma-by-lemma review within the project. The asymmetry of the physical free-face law remains open. |
| 19–20 November | The H and Ha investigations found a short-loop density difference, an obstruction to local recovery, positive gain in a zero-wall column, and a negative correction from removing a full straight wall. The first transverse period doubling gave a strict gain. The signed tail of the three-dimensional series remains unresolved. |
| 29 November | Proved cubic minimality among periodic uniform-registry ice-I polytypes. Rechecked closed-trail enumeration through length 24 and the integer inequalities for two 21-bit frontier operators, yielding the three-dimensional bounds above. Also proved a weighted cycle lower bound for Eulerian graphs of varying degrees. |
| 2 December | Formalized in Lean 4 the matrix inequality behind both stacking extrema on a fixed cross-section: for a nonnegative matrix $A$ with positive Perron vectors and any word $W$ of length $L$ in $A$ and $A^{\mathsf T}$, $\rho(A)^L\le\rho(W)$ and $\rho(W)^2\le\rho(AA^{\mathsf T})^L$. Derived two first-order sufficient criteria for a strict bulk gap. Floating-point computations on cylinders found that the Ih–Ic gap grows with $c$-axis flux density $x$ as about $1.2\times10^{-3}x^2$, three orders of magnitude above the zero-flux gap. On all inequivalent tori of 12 to 20 cells the zero-flux gap grows with area, and a fitted local potential with Monte Carlo sampling gives a rough bulk estimate of $7\times10^{-7}$ per vertex. |
| 12 December | Proved that the normality fidelity per transverse site is strictly below one. Alternation strictly maximizes the limiting count per molecule at fixed height four. The proof includes two independent exact counts and three Lean lemmas. |
| 12 December | Related uniqueness of the two three-dimensional extrema to the Ih–Ic equality question and derived a three-count test with an explicit boundary cost. |
| 14 December | [Proposed an analytic proof of strict three-dimensional separation](paper/ice-gap.pdf) using fixed windows, a surface variational principle and two planar boundary tests. |
| 15 December | [Proved the strict order in Lean](lean/README.md) from the finite ice-rule counts and [wrote out the discrete argument](output/pdf/ice-entropy-lean.pdf). |

## Proofs and verification

- [Three-dimensional strict comparison](lean/IceEntropy/StrictEntropy.lean) · [Count ratio](lean/IceEntropy/CountGap.lean) · [Axiom audit](lean/Audit.lean) · [Reproduction script](scripts/verify_lean.py)
- [Extremal rigidity and the density of stacking faults](paper/stacking-rigidity.md) · [Local identity checks](scripts/stacking_rigidity.py) · [Three-count test](scripts/stacking_certificate.py) · [Lean matrix estimate](lean/IceEntropy/StackingRigidity.lean)
- [Four-layer strictness and the normality fidelity](paper/normality.md) · [Integer checker](scripts/strict_normality.py) · [Lean lemmas](lean/IceEntropy/NormalityGap.lean)
- [Lean 4 source](lean/IceEntropy.lean) includes the ice-rule definitions, a finite-sum Schur bound, cap and recovery lemmas, finite certificates and algebraic results from Ha-6 through Ha-11, and the word sandwich theorem (`IceWord.sandwich` in `lean/IceEntropy/WordSandwich.lean`). The manuscripts give the full arguments for three-dimensional minimality, the new entropy bounds, and the conditional free-face theorem.
- [Research notes](RESEARCH.md) trace the proof dependencies, finite evidence, and open steps.
- Stacking extrema and three-dimensional entropy bounds. [TeX](paper/stacking-entropy.tex) · [PDF](paper/stacking-entropy.pdf)
- Free-face criterion for strict inequality. [TeX](paper/free-face-criterion.tex) · [PDF](paper/free-face-criterion.pdf)

## Reproduce the December checks

Run from the repository root with Python 3.10 or newer. The first check uses only the standard library. The others require NumPy. The optional gmpy2 package speeds up the ten-slot run.

~~~sh
python3 scripts/strict_normality.py
python3 scripts/stacking_rigidity.py
python3 scripts/stacking_certificate.py 3 3 2
python3 scripts/normality_moments.py --ten
~~~

The first check should print PASS. The second compares all 16,384 entries of the seven-slot transformation. The third should report INCONCLUSIVE for this small rectangle. The last run tests narrow cylinders without the bulk boundary penalty. Its positive ten-slot result therefore applies only to that cylinder.

## Build the manuscripts and the Lean library

To build the current paper, run the following command from the repository root with Python 3.10 or newer and pdfLaTeX on the search path.

~~~sh
python3 -B scripts/build_arxiv.py
~~~

The [build script](scripts/build_arxiv.py) packages the [LaTeX sources](paper/arxiv/main.tex) and five vector figures. It extracts the archive into a temporary directory and runs pdfLaTeX three times with shell escape disabled. The outputs are the [35-page PDF](output/pdf/ice-entropy-lean.pdf) and the [arXiv source archive](output/arxiv/ice-entropy-lean.zip). To build from the ZIP, extract it and run pdfLaTeX three times on `main.tex`.

To rebuild the earlier [14 December draft](paper/ice-gap.tex), run the following from the repository root.

~~~sh
cd paper
pdflatex -halt-on-error -no-shell-escape ice-gap.tex
pdflatex -halt-on-error -no-shell-escape ice-gap.tex
pdflatex -halt-on-error -no-shell-escape ice-gap.tex
cd ..
~~~

Install [Elan](https://github.com/leanprover/elan). The public Lean project pins Mathlib to a Git revision. Run these commands from the repository root.

~~~sh
(cd lean && lake exe cache get)
python3 -B scripts/verify_lean.py
~~~

The script builds the full library, checks the strict statements against the two physical patterns, and audits all project declarations. Add `--replay` to check the exported proof with the Lean kernel, lean4lean and nanoda. See the [Lean guide](lean/README.md) for the definitions, proof dependencies and toolchain.

Both earlier TeX files include their own bibliography. Run these commands from the repository root to render the PDFs in `paper/`.

~~~sh
cd paper
for name in stacking-entropy free-face-criterion; do
    pdflatex -halt-on-error "$name.tex"
    pdflatex -halt-on-error "$name.tex"
done
~~~
