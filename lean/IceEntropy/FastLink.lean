module

public import IceEntropy.FastUpper

/-! The upper and lower estimates identify the cylinder, forcing its measured response to be nonpositive. -/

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
  {T : ℕ → P → ℝ} {D : ℕ → ℝ}
  {f : ℝ → ℝ}

namespace Frame
variable (a : Frame N H β G D B)
  (d : Data diamondCost R F M) (m : Material (1/2) 1 (anchor F B ξ))
  (w : Cylinder (1/2) 1 1 B f (anchor F B ξ) W)
  (z : ∀ n, Witness (a.probe W n) (H n) (N n/i) (β n) (G n) (Z n))
  (v : ∀ n, Lip (1/2) 1 (V n))
  (p : ∀ n, Presents (N n) (H n*N n) (V n) (Z n))

include d m w z v p
omit [NeZero i] in
theorem below (o : Odd i) :
    LimitData i N H β Z V F B ξ (energy (anchor F B ξ) (cell 1) W) := by
  refine ⟨a.tall,a.div,o,fun n => (z n).field,v,p,
    (Upper.of_limit a.test_limit).mono (.of_forall fun n => (z n).test),?_⟩
  intro h
  have e := (a.corr d ξ).const_mul (h:ℝ)
  rw [mul_zero] at e
  apply ((a.upper d m w z).add_small e).mono
  filter_upwards [a.tall.eventually (eventually_ge_atTop h)] with n hn
  have l := Nat.mul_le_mul_right (N n) hn
  have t := (z n).field
  have b := (a.tame w.adm.lip n).cost _ t.free.base
  have r := (abs_le.mp (adjust (cut t l) F B ξ (G n))).2
  unfold score
  linarith only [b.1,r,excess_cut t l (G n)]

omit [NeZero i] in
theorem matching (u : Lip (1/2) 1 U) (l : TendstoLocallyUniformly V U atTop) :
    Match U W := by
  refine forced_match a.fine u w.adm.lip v
    (fun n => change_lip a.limit_bd (a.bound n) w.adm.lip) (pointwise l)
    (change_limit a.mean W) p a.nn a.wide ((a.upper d m w z).mono ?_)
  exact .of_forall fun n => le_add_of_nonneg_left ((z n).field.nonneg _)

theorem identify_test (o : Odd i) (u : Lip (1/2) 1 U)
    (r : Period 1 B U) (l : TendstoLocallyUniformly V U atTop) :
    DiamondTests.observation R B W (1/(i:ℝ)) ≤ 0 := by
  have y := a.below d m w z v p o
  have eq := a.matching d m w z v p u l
  obtain ⟨fin,b⟩ := y.lower d m u l
  obtain ⟨fixed,lo⟩ := identify m w u r eq fin b
  rw [observation_eq d.response w.adm.lip w.adm.per,
    ← fixed,fit_box]
  exact y.nonpositive d m u l lo

end Frame

end
end IceEntropy.Fast
