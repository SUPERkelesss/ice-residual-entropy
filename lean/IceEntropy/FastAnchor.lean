module

public import IceEntropy.FastSeparation
public import IceEntropy.ScalarGridAlgebra

/-! Compare the forced excess on a finite slab with a fixed supporting plane at the limiting mean. The error scales only with the observed depth. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {R : ℝ → ℝ → ℝ} {F M U : P → ℝ} {ξ b j y : ℝ}

def anchored (F : P → ℝ) (B ξ : ℝ) (a : Tilt) :=
  charge a - F (B,0) - ξ*((projection a).1-B)

def field (V : Flow (ZMod N)) (i k : ℕ) := V.row up k i

def account (F : P → ℝ) (B ξ : ℝ) (V : Flow (ZMod N)) (t : ℕ) :=
  total N t (fun i k => anchored F B ξ (field V i k))

omit [NeZero N] in
theorem field_projection (h : Presents N t U V) {i : ℕ} (a : i < N) (e : k < t) :
    projection (field V i k) = stencil N U i k :=
  (project_marks _ _ _).trans (h.state_eq a e)

theorem valid (v : Scalar up t B V) : Valid (1/2) 1 B t V :=
  ⟨v.mean,fun _ l => v.free.bound l,fun _ l x => (v.free.ok.bounds l x).2.1,v.free.div⟩

theorem price_le (d : Data diamondCost R F M) (v : Scalar up t b V)
    (h : Presents N t U V) (B ξ : ℝ) :
    price N t (anchor F B ξ) U ≤ account F B ξ V t := by
  apply total_mono
  intro i hi k hk
  rw [← field_projection h hi hk,anchor,anchored]
  exact sub_le_sub (sub_le_sub (charge_least d (v.free.ok k hk _)) le_rfl) le_rfl

theorem partial_response (v : Scalar up t B V) (e : m ≤ t) :
    total N m (fun i k => direction (field V i k)) = response V m B := by
  unfold field
  rw [total_zmod N m (fun k x => direction (V.row up k x)),response]
  congr 1
  apply sum_congr rfl
  intro k hk
  have z := (mem_range.mp hk).trans_le e
  simp only [Flow.row,up,direct_marks,expect_sub_distrib,← expect_div,v.mass z,observed]

def correction (F : P → ℝ) (B ξ b g : ℝ) :=
  |floorCost true b g-F (B,0)-ξ*(b-B)| + |g|

theorem account_eq (v : Scalar up t b V) (F : P → ℝ) (B ξ g : ℝ) :
    account F B ξ V t = excess V up t b g +
      (∑ k ∈ range t, (floorCost true b g-F (B,0)-ξ*(b-B)+g*(𝔼 x, V.q k x)))/N := by
  unfold account field
  rw [total_zmod N t (fun k x => anchored F B ξ (V.row up k x)),
    layers,← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp only [anchored,layer,atCost,Flow.row,up,project_marks,expect_sub_distrib,
    Fintype.expect_const,← mul_expect,v.mass (mem_range.mp hk)]
  ring

theorem adjust (v : Scalar up (H*N) b V) (F : P → ℝ) (B ξ g : ℝ) :
    |account F B ξ V (H*N)-excess V up (H*N) b g| ≤ H * correction F B ξ b g := by
  rw [account_eq v,add_sub_cancel_left,abs_div,abs_of_pos (res_pos N),div_le_iff₀ (res_pos N)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => correction F B ξ b g)
    (fun k hk => ?_)).trans_eq ?_)
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply add_le_add le_rfl
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ =>
      (v.free.ok.bounds (mem_range.mp hk) _).2.2.trans (by norm_num))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  ring

end
end IceEntropy.Fast
