module

public import IceEntropy.FastRecovery
public import IceEntropy.FastSampleLimit

/-! A sequence of scalar tests with a limiting interior mean. No relative speed between height, force and trace penalty is assumed. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open PlaneClass (energy)
open PlaneClass (Admits cost_flatten slope_shift)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))} {Q : ∀ n, Penalty (ZMod (N n))}
  {R : ℝ → ℝ → ℝ} {F M U W : P → ℝ} {i : ℕ} [NeZero i]
  {B ξ C c ε : ℝ}
  {T : ℕ → P → ℝ} {D : ℕ → ℝ} {u v : ∀ n, ZMod (N n) → ℝ}

structure Frame (N H : ℕ → ℕ) (β G D : ℕ → ℝ) (B : ℝ) : Prop where
  fine : Tendsto N atTop atTop
  tall : Tendsto H atTop atTop
  div : Divisible N
  small : Tendsto G atTop (𝓝 0)
  wide : Tendsto D atTop atTop
  mean : Tendsto β atTop (𝓝 B)
  pos : 0 < B
  lt : B < 1/2
  nn : ∀ n, 0 ≤ D n
  room : ∀ n, ∃ h, Interior (β n) (G n) h

def Supply (N H : ℕ → ℕ) [∀ n, NeZero (N n)] (β G D : ℕ → ℝ) :=
  ∀ i : ℕ, Odd i → ∀ᶠ n in atTop, ∀ q : Penalty (ZMod (N n)), Tame q (D n) →
    ∃ Z, Witness q (H n) (N n/i) (β n) (G n) Z

namespace Frame
variable (a : Frame N H β G D B)
include a

omit [∀ n, NeZero (N n)] in
theorem sub {j : ℕ → ℕ} (h : Tendsto j atTop atTop) :
    Frame (N ∘ j) (H ∘ j) (β ∘ j) (G ∘ j) (D ∘ j) B :=
  ⟨a.fine.comp h,a.tall.comp h,a.div.sub h,a.small.comp h,a.wide.comp h,a.mean.comp h,
    a.pos,a.lt,fun _ => a.nn _,fun _ => a.room _⟩

omit [∀ n, NeZero (N n)] in
theorem bound (n) : |β n| ≤ 1/2 := (a.room n).choose_spec.bound

omit [∀ n, NeZero (N n)] in
theorem limit_bd : |B| < 1/2 := by rw [abs_of_pos a.pos]; exact a.lt

omit [∀ n, NeZero (N n)] in
theorem corr (d : Data diamondCost R F M) (ξ : ℝ) :
    Tendsto (fun n => correction F B ξ (β n) (G n)) atTop (𝓝 0) :=
  correction_limit d a.limit_bd.le (.of_forall a.bound) a.mean a.small ξ

omit [∀ n, NeZero (N n)] in
theorem zero_corr (d : Data diamondCost R F M) (ξ : ℝ) :
    Tendsto (fun n => correction F B ξ (β n) 0) atTop (𝓝 0) :=
  correction_limit d a.limit_bd.le (.of_forall a.bound) a.mean tendsto_const_nhds ξ

omit [∀ n, NeZero (N n)] in
theorem fee_limit (d : Data diamondCost R F M) (ξ : ℝ) :
    Tendsto (fun n => fee F B ξ (β n) (G n)) atTop (𝓝 0) := by
  simpa only [fee,mul_zero,add_zero] using ((a.zero_corr d ξ).const_mul 2).add (a.corr d ξ)

omit [∀ n, NeZero (N n)] in
theorem test_limit :
    Tendsto (fun n => (|DiamondBackground.rho (β n) (G n)|+3*G n)/2) atTop (𝓝 0) := by
  have l := DiamondBackground.rho_limit (fun n => in_J (a.bound n)) a.small
  simpa using (l.abs.add (a.small.const_mul 3)).div_const 2

omit [∀ n, NeZero (N n)] in
theorem near_limit :
    Tendsto (fun n => 3*G n+3*(G n)^2) atTop (𝓝 0) := by
  simpa using (a.small.const_mul 3).add ((a.small.pow 2).const_mul 3)

end Frame

end
end IceEntropy.Fast
