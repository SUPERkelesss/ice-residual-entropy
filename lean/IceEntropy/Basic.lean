module

/-
Formal foundations for the residual entropy of ice.

This file defines the ice rule, configuration counts, and the configuration
constant in Lean 4 and Mathlib. See `StrictEntropy` for the strict
comparison and `CountGap` for its consequence for finite counts.

* Vertices represent oxygen atoms. Bonds are hydrogen bonds between neighbors.
* Orient each bond toward the endpoint nearer its proton.
* On a four-regular network, the Bernal–Fowler rule requires two incoming and
  two outgoing bonds at every vertex.
* The configuration count `Z_N` is the number of Eulerian orientations.
* The configuration constant is `w = lim_N Z_N^(1/N)`. The residual entropy
  per molecule is `k_B log w`.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace IceEntropy

open Filter Finset Topology

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]

/-- An ice network has vertex type `V` and bond type `B`.
Endpoints are given by `ends b`, and `no_loop` excludes self-loops.
The oxygen networks of hexagonal ice (wurtzite) and cubic ice (diamond)
are instances with different graph isomorphism classes. -/
structure Network (V B : Type*) where
  ends : B → V × V
  no_loop : ∀ b, (ends b).1 ≠ (ends b).2

namespace Network

variable (N : Network V B)

/-- The head of bond `b` is its first endpoint when `o b` is true
and its second endpoint otherwise. -/
def head (o : B → Bool) (b : B) : V :=
  if o b then (N.ends b).1 else (N.ends b).2

/-- The in-degree of `v` counts bonds whose head is `v`. -/
def inDeg (o : B → Bool) (v : V) : ℕ :=
  (univ.filter (fun b => N.head o b = v)).card

/-- The ice rule requires two incoming bonds, and hence two nearby
protons, at each oxygen atom. -/
def IceRule (o : B → Bool) : Prop :=
  ∀ v : V, N.inDeg o v = 2

/-- The configuration count is the number of orientations satisfying
the ice rule. -/
noncomputable def count : ℕ := by
  classical
  exact (univ.filter (fun o : B → Bool => N.IceRule o)).card

/-- The residual entropy per molecule in units of `k_B`. -/
noncomputable def entropyPerMolecule (w : ℝ) : ℝ := Real.log w

end Network

/-- The sequence of counts `Z` has configuration constant `w` when
`(Z n)^(1/n)` converges to `w`. Counts in lattice models come from
finite tori or layer stacks. Establishing this limit requires a separate
argument for the chosen family of ice networks. -/
def IsConfigConstant (Z : ℕ → ℕ) (w : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (Z n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 w)

/-- Pauling's 1935 estimate of the configuration constant is `3/2`. -/
noncomputable def paulingW : ℝ := 3 / 2

/-- The approximate configuration constant from Nagle's 1966 series expansion. -/
noncomputable def nagleW : ℝ := 1.50685

/-- Equality of configuration constants, excluded for the two limits by
`MolecularConstant.unequal`. -/
def HexCubicEntropyEquality (wHex wCub : ℝ) : Prop := wHex = wCub

/-- The known Onsager–Dupuis ordering puts the hexagonal configuration
constant at least as high as the cubic one. -/
def HexGeCubic (wHex wCub : ℝ) : Prop := wCub ≤ wHex

end IceEntropy
