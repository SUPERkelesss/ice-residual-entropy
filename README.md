# Proton configurational residual entropy of ice I

**Status as of 12 December 2026.** In the ideal equal-weight ice-rule model, let $w=\lim Z(G)^{1/|V(G)|}$. The configurational residual entropy per water molecule is $k_B\log w$.

$$
1.50645556 < w_{\mathrm{Ic}}\leq w_\sigma\leq w_{\mathrm{Ih}}<1.5134461,
\qquad w_{\mathrm{Ic}}<1.5129971 .
$$

Here $\sigma$ is any periodic uniform-registry ice-I stacking. A common Perron-weighted geometric mean and a three-dimensional local limit establish cubic minimality. Chen and Ran established hexagonal stacking as a maximizer. Equality of $w_{\mathrm{Ih}}$ and $w_{\mathrm{Ic}}$ in three dimensions remains open.

## Latest results

[The three-dimensional comparison](paper/stacking-rigidity.md) gives a dichotomy. Either every periodic uniform-registry stacking has the same entropy, or the hexagonal and cubic stackings are the unique maximizer and minimizer up to symmetry. In the latter case the entropy difference from each extreme has a positive lower bound proportional to the density of departures from that stacking.

| Geometry | Result |
| --- | --- |
| Four layers closed once, with the transverse plane growing | [Alternation strictly beats every nonalternating word.](paper/normality.md) |
| A four-layer unit repeated in three dimensions | The repeated $++--$ word ties Ih exactly when Ic ties Ih. Which case occurs remains open. |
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

## Proofs and verification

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

## Build the Lean project and manuscripts

Install [Elan](https://github.com/leanprover/elan). Use a prebuilt Mathlib cache for the pinned dependency before building the project.

~~~sh
cd lean
lake exe cache get
lake build
~~~

The Lean build checks the formalized matrix estimates and finite lemmas. The full graph and thermodynamic-limit arguments are in the manuscripts. To inspect the new matrix theorem after building, run this in the Lean directory.

~~~sh
printf '%s\n' 'import IceEntropy' '#print axioms IceEntropy.StackingRigidity.dyadic_gram' | lake env lean --stdin
~~~

Both TeX files include their own bibliography. Run these commands from the repository root to render the PDFs in `paper/`.

~~~sh
cd paper
for name in stacking-entropy free-face-criterion; do
    pdflatex -halt-on-error "$name.tex"
    pdflatex -halt-on-error "$name.tex"
done
~~~
