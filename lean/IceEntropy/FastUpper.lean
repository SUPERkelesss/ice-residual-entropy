module

public import IceEntropy.FastFrame

/-! Upper bound against the actual cylinder. The trial has zero discrepancy for every mesh and every penalty coefficient. -/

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
  {f : ℝ → ℝ}

namespace Frame
variable (a : Frame N H β G D B)

def probe (a : Frame N H β G D B) (W : P → ℝ) (n : ℕ) : Penalty (ZMod (N n)) :=
  force (N n) (change B (β n) W) (a.nn n)

theorem tame (w : Lip (1/2) 1 W) (n : ℕ) : Tame (a.probe W n) (D n) :=
  force_tame (change_lip a.limit_bd (a.bound n) w) _ (a.nn _)

theorem attainable (d : Data diamondCost R F M) (m : Material (1/2) 1 (anchor F B ξ))
    (w : Cylinder (1/2) 1 1 B f (anchor F B ξ) W) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ P : Flow (ZMod (N n)), Scalar up (H n*N n) (β n) P ∧
      score (a.probe W n) P up (H n*N n) (β n) (G n) ≤
        energy (anchor F B ξ) (cell 1) W + ε := by
  let C := energy (anchor F B ξ) (cell 1) W
  have s : Stable 0 := mem_of_mem_nhds stable_near
  obtain ⟨k,hk⟩ := (sealing s (C+1) (half_pos he)).exists
  have price' := sample_limit m.cont w.adm.lip a.limit_bd a.bound a.mean a.fine k
  have le := box_le m w.adm.lip w.finite k
  have z := price'.add ((a.zero_corr d ξ).const_mul (k:ℝ))
  have g := price'.add ((a.fee_limit d ξ).const_mul (k:ℝ))
  rw [mul_zero,add_zero] at z g
  filter_upwards [a.fine.eventually hk,a.tall.eventually (eventually_ge_atTop k),
    z.eventually (gt_mem_nhds (le.trans_lt (lt_add_of_pos_right C one_pos))),
    g.eventually (gt_mem_nhds (le.trans_lt (lt_add_of_pos_right C (half_pos he))))]
    with n cap tall bd near
  obtain ⟨P,v,e,y⟩ := recover d (change_lip a.limit_bd (a.bound n) w.adm.lip)
    (change_period w.adm.per (β n)) (a.room n).choose_spec cap tall bd.le
  refine ⟨P,v,?_⟩
  rw [score,probe,e,force_zero,add_zero]
  unfold C at near
  linarith only [y,near]

omit [NeZero i] in
theorem upper (d : Data diamondCost R F M) (m : Material (1/2) 1 (anchor F B ξ))
    (w : Cylinder (1/2) 1 1 B f (anchor F B ξ) W)
    (z : ∀ n, Witness (a.probe W n) (H n) (N n/i) (β n) (G n) (Z n)) :
    Upper (fun n => score (a.probe W n) (Z n) up (H n*N n) (β n) (G n))
      (energy (anchor F B ξ) (cell 1) W) := by
  intro ε he
  filter_upwards [a.attainable d m w (half_pos he),
    a.near_limit.eventually (gt_mem_nhds (half_pos he))] with n y g
  obtain ⟨P,v,b⟩ := y
  linarith only [b,g,(z n).near P v]

end Frame

end
end IceEntropy.Fast
