module

public import IceEntropy.FastLimitData

/-! First seal a sampled competitor at zero force on a fixed slab. Then switch to the actual force and append its exact background without accumulating an error on the growing domain. -/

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

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {R : ℝ → ℝ → ℝ} {F M U : P → ℝ} {ξ b j y : ℝ}

theorem realize (d : Data diamondCost R F M) (a : Lip (1/2) 1 U) (p : Period 1 b U)
    (N : ℕ) [NeZero N] (t : ℕ) (B ξ : ℝ) :
    ∃ V : Flow (ZMod N), Scalar up t b V ∧ V.b 0 = (sample N U).b 0 ∧
      account F B ξ V t = price N t (anchor F B ξ) U := by
  have w := sample_valid p a N t
  have z (k : ℕ) (x : ZMod N) :
      ((sample N U).b (k+1) x,(sample N U).j k x) ∈ AngularDomination.rect (1/2) 1 :=
    stencil_mem a x.val k
  choose q ok eq using fun k x => lift_optimal d (z k x)
  let V := {sample N U with q := q}
  have v : Scalar up t b V := by
    refine ⟨⟨?_,fun k _ p => ok k p,w.bd 0 (Nat.zero_le _)⟩,w.mass⟩
    intro k hk x
    simpa only [V,diff,sub_zero,sub_self,add_zero] using w.div k hk x
  have r : Presents N t U V := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨V,v,rfl,total_eq ?_⟩
  intro i hi k hk
  rw [← field_projection r hi hk,anchored,anchor]
  have g : charge (field V i k) = F (projection (field V i k)) := by
    rw [field,Flow.row,up,project_marks]
    exact eq k i
  rw [g]

theorem interior_zero (a : Interior b g h) : Interior b 0 h := by
  refine ⟨a.margin,a.pos,a.small,?_⟩
  intro s
  cases s <;> simp [DiamondBackground.rho_zero (in_J a.bound)]

def fee (F : P → ℝ) (B ξ b g : ℝ) :=
  2*correction F B ξ b 0 + correction F B ξ b g

theorem recover (d : Data diamondCost R F M) (u : Lip (1/2) 1 U) (p : Period 1 b U)
    (a : Interior b g h) (cap : CanSeal N k 0 D ε) (l : k ≤ H)
    (bd : price N (k*N) (anchor F B ξ) U + k*correction F B ξ b 0 ≤ D) :
    ∃ V : Flow (ZMod N), Scalar up (H*N) b V ∧ V.b 0 = (sample N U).b 0 ∧
      excess V up (H*N) b g ≤ price N (k*N) (anchor F B ξ) U + k*fee F B ξ b g + ε := by
  obtain ⟨V,v,o,t⟩ := realize d u p N (k*N) B ξ
  have e := (abs_le.mp (adjust v F B ξ 0)).1
  have y : excess V up (k*N) b 0 ≤ D := by linarith only [e,t,bd]
  obtain ⟨W,w,x,r,bw⟩ := cap (interior_zero a) v y
  obtain ⟨Z,z,_,s,j⟩ := pad w x a (Nat.mul_le_mul_right N l)
  refine ⟨Z,z,s.trans (r.trans o),?_⟩
  rw [j,fee]
  linarith only [e,t,bw,(abs_le.mp (adjust w F B ξ 0)).2,
    (abs_le.mp (adjust w F B ξ g)).1]

end
end IceEntropy.Fast
