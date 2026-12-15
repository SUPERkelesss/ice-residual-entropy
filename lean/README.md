# Strict separation of the entropies of cubic and hexagonal ice

[Main theorem](IceEntropy/StrictEntropy.lean) · [Count comparison](IceEntropy/CountGap.lean) · [Audit](Audit.lean) · [Verification script](../scripts/verify_lean.py)

The theorem `IceEntropy.ThermodynamicLimit.sIc_lt_sIh` has type `sIc < sIh`. It takes no arguments. The corresponding theorem for configuration constants is `IceEntropy.MolecularConstant.ic_lt_ih`.

## Statements and normalization

[Basic](IceEntropy/Basic.lean) defines legal orientations by requiring in-degree two at every vertex. [NetworkCount](IceEntropy/NetworkCount.lean) realizes an orientation as one bit for each bond of a four-port routing and equates the ice partition function with the cardinality of the legal set.

The transverse coordinates form $\mathbb Z/a\times\mathbb Z/b$. The three within-layer bonds have offsets $0,e_1,e_2$ or their negatives. The fourth goes to the next layer at the same transverse coordinate. [PhysicalBoxes](IceEntropy/PhysicalBoxes.lean) uses the positive pattern throughout for Ic and alternates signs for Ih. Each cell has two vertices. A cubic repeat contains one layer and a hexagonal repeat contains two.

[BoxRates](IceEntropy/BoxRates.lean) divides the natural logarithm of the count by the number of vertices. [ThermodynamicLimit.valid](IceEntropy/ThermodynamicLimit.lean) proves convergence along every sequence for which the two transverse lengths and the number of repeats tend to infinity independently. Each limiting entropy $s$ is unique. [MolecularConstant.tendsto_count](IceEntropy/MolecularConstant.lean) identifies $\exp(s)$ with the limit of the count raised to the reciprocal number of vertices.

At equal size $4abh$, write $Z_{\rm Ih}(a,b,h)$ for the count with $h$ hexagonal repeats and $Z_{\rm Ic}(a,b,2h)$ for the count with $2h$ cubic repeats. [CountGap.limit](IceEntropy/CountGap.lean) and the main theorem give

$$
\lim_{a,b,h\to\infty}\frac{1}{4abh}\log
\frac{Z_{\rm Ih}(a,b,h)}{Z_{\rm Ic}(a,b,2h)}
= s_{\rm Ih}-s_{\rm Ic}>0.
$$

`CountGap.exponential` gives $\epsilon>0$ and $m>0$ such that $e^{4abh\epsilon} Z_{\rm Ic}(a,b,2h)<Z_{\rm Ih}(a,b,h)$ for every $a,b,h\ge m$. The proof supplies existence, without an evaluated numerical threshold or gap. The comparison concerns the equal-weight ice rule on these networks. Energetic corrections and vibrational entropy lie outside the model.

## Reproduction

Install [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) specifies Lean 4.36.0-rc2 and the [Lake configuration](lakefile.toml) pins Mathlib at `6da929dc62a7af33b577a22d4a01c08ddfd4f8f6`. Use the commands below from the repository root.

~~~sh
(cd lean && lake exe cache get)
python3 -B scripts/verify_lean.py
~~~

The script runs `lake build IceEntropy`, checks the theorem statements directly against `entropy PhysicalBoxes.ic` and `entropy PhysicalBoxes.ih`, audits the dependencies of every local declaration, checks that the root covers all project modules, and inspects individual axiom reports. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The December 15 public snapshot covers 729 modules including the library root and seven earlier certificate files. The audit found 8,887 declarations including 6,562 theorem entries. The script also checks 505 named axiom reports. These counts refer to this toolchain and snapshot.

For an independent replay, run the following on a system with the three checkers bundled in the pinned Lean distribution. This also performs the checks above. It exports the theorem and its transitive dependencies once, then checks that same file with `leanchecker --from-export`, `lean4lean --import` and `nanoda_bin`. The temporary export uses about 540 MiB and is removed when the script finishes.

~~~sh
python3 -B scripts/verify_lean.py --replay
~~~

To inspect just the main declarations after building, run this in `lean/`.

~~~sh
lake env lean --stdin <<'LEAN'
import IceEntropy
open IceEntropy IceEntropy.ThermodynamicLimit
#print PhysicalBoxes.ic
#print PhysicalBoxes.ih
#print ThermodynamicLimit.IsEntropy
#check ThermodynamicLimit.valid
#check ThermodynamicLimit.sIc_lt_sIh
#check MolecularConstant.ic_lt_ih
#check CountGap.exponential
#print axioms IceEntropy.ThermodynamicLimit.sIc_lt_sIh
#print axioms IceEntropy.MolecularConstant.ic_lt_ih
#print axioms IceEntropy.CountGap.exponential
LEAN
~~~

## How the proof closes

The formal proof retains finite meshes through the local replacements. This changes the order of several limits in the [December 14 manuscript](../paper/ice-gap.pdf). The continuous interfaces in [VariationalGap](IceEntropy/VariationalGap.lean) and [DiamondTests](IceEntropy/DiamondTests.lean) remain useful sufficient conditions. The unconditional proof uses the following route.

### From ice counts to a surface comparison

1. [PeriodicExtrema.extrema](IceEntropy/PeriodicExtrema.lean) bounds every periodic word between the endpoints. Under the reverse inequality, [BulkRigidity.window](IceEntropy/BulkRigidity.lean) forces agreement in the limit of the two exposed distributions on each fixed finite window. All window parameters are fixed before enlarging the exterior torus.
2. [PairGraph.diamond_bulk](IceEntropy/GibbsBulk.lean) constructs the bulk cost from finite cubes. The argument includes the [saturated-face entropy](IceEntropy/HoneyEntropy.lean) and strictness away from common edges. [DerivedDensities.derive](IceEntropy/DerivedDensities.lean) supplies the planar densities and the transverse response for this same cost.
3. [OpenLargeDeviation](IceEntropy/OpenLargeDeviation.lean) gives finite upper and lower bounds on the opened graph. [Prism.periodic](IceEntropy/PrismPeriodic.lean) passes to periodic flows. [Mesh.free_to_sealed](IceEntropy/MeshSeal.lean) controls the change from a free top to zero top flux at large height. [Mesh.surface](IceEntropy/MeshSurface.lean) then compares different stackings on a common rectangular mesh.
4. [Mesh.moment](IceEntropy/MeshEstimate.lean) approximates the centered log moment independently of the reverse inequality. Comparing four potentials on one opened graph gives [submodularity](IceEntropy/MeshSubmod.lean). [Mesh.rules](IceEntropy/MeshRules.lean) provides the comparison and submodularity estimates for bounded variation potentials, including the ones obtained by linearizing quadratic penalties.

### Producing an interior window

[Slow.same_trace](IceEntropy/SlowTie.lean) compares regularized bottom traces in the positive and alternating stacks. To compare the latter with the mixed planar cost, split the tangential flux into two components and delay one by one sign block. A [telescoping correction](IceEntropy/LagBuffer.lean) preserves divergence and the bottom flux. [Lag.CanSwitch.lower](IceEntropy/LagComparison.lean) and [Lag.CanSwitch.upper](IceEntropy/LagComparison.lean) control the cost and all bottom primitives in both directions.

[Slow.comparison](IceEntropy/SlowComparison.lean) now gives near minimizers of the step problem, and [Slow.Path.extract](IceEntropy/SlowOptimal.lean) gives a genuine optimizer in the limit. [StepProblem.step_response](IceEntropy/StepResponse.lean) selects a force for which every optimizer has bottom slopes in $(-1/2,0)$ on a set of positive measure. A bound on [translations](IceEntropy/SlowRegular.lean) lets [Slow.Profiles.interior](IceEntropy/SlowInterior.lean) pass this information back to the original block averages. [Slow.Clearance.pick](IceEntropy/SlowRegion.lean) selects a strip of whole blocks away from both jumps, with small mean oscillation and a reference value in a fixed compact subinterval of $(0,1/2)$.

### Testing and ruling out the window

[Localize.Plan.localize](IceEntropy/LocalComparison.lean) inserts and extracts scalar trials in the strip, accounting for the correction to divergence at its edges. [Fast.localized](IceEntropy/FastWitness.lean) uses a reversed slab to obtain both near optimality and a one-sided response bound for the same scalar flow.

A penalty on [bottom primitives](IceEntropy/FastTracePenalty.lean) prescribes the cylinder trace in the limit. [Fast.Frame.attainable](IceEntropy/FastUpper.lean) constructs upper trials with exactly zero penalty. [ScalarGrid.lower](IceEntropy/ScalarGridUpper.lean) gives the lower bound by averaging discrete gradients on coarse cells, using Jensen's inequality and exhausting the half-cylinder. [Fast.separation](IceEntropy/FastSeparation.lean) controls the nonlinear response by the excess energy of a lift. [Fast.Frame.identify_test](IceEntropy/FastLink.lean) thus forces nonpositive response at every fixed odd reciprocal depth. This contradicts [PlaneClass.positive_slab](IceEntropy/CylinderSign.lean) at sufficiently small depth.

### Order of choices

At stage $n$, [Slow.settings](IceEntropy/SlowSettings.lean) first fixes the small positive force, fast height, penalty budget, tolerances and strip fraction. [Slow.period_length](IceEntropy/SlowResolution.lean) then chooses an even slow period $L=A^{11}$ large enough for these choices. [Slow.select_grid](IceEntropy/SlowGrid.lean) chooses the slow height, sign width $2d+1$ and microscopic resolution $N$ in that order. Every odd $i\le n$ satisfies $i(2d+1)\mid N$.

[Slow.stage](IceEntropy/SlowStage.lean) works for every later choice of the interior margin. The slow limit supplies that margin on a subsequence. [Slow.reject](IceEntropy/SlowSequence.lean) extracts a convergent sequence of interior means and applies [Fast.Frame.obstruction](IceEntropy/FastObstruction.lean). [StrictEntropy](IceEntropy/StrictEntropy.lean) discharges the reverse inequality and states both strict conclusions.
