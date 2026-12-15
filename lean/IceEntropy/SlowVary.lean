module

public import IceEntropy.SlowDepth

/-! Integrated control of short translations bounds the mean oscillation of sliding windows. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
open PlaneClass (Lip Material Period FiniteCost cell energy)
open StepProblem (Optimal)
open ScalarGrid (ix ix_meas ix_mean pointwise)
open MeasureTheory
noncomputable section

variable {L N l T d : ℕ} [NeZero L] [NeZero N] {σ τ : ℕ → Bool}
  {c g ζ δ η ε C : ℝ} {U V : Flow (Space L N)}
  {i h : ℕ} {R : ℝ → ℝ → ℝ} {F M W Z : LogGeometry.P → ℝ} {A : Flow (ZMod (L*N))}
variable {κ t : ℝ} {m k : ℕ} {b : ZMod L → ℝ}

def Vary (b : ZMod L → ℝ) (κ : ℝ) :=
  ∀ t : ℝ, 0 < t → κ ≤ t → ∀ j ≤ L, (j:ℝ)/L ≤ t^2 →
    gap (slide (j:ZMod L) b) b ≤ 20*t

theorem reference.vary {z : 0 < ζ} (u : reference L N l T d σ c g ζ z.le U)
    (a : Rules N (X L N) (Y L N) T d (traceCap L c g ζ) η)
    (hl : 0 < l) (e : η ≤ ζ*κ^2) (p : 0 ≤ κ) (r : (l:ℝ)/L ≤ κ^2) :
    Vary (profile (U.b 0)) κ := by
  intro t ht kt j hj jt
  have s := sq_le_sq₀ p ht.le |>.mpr kt
  have v : 2*η/(ζ*t) ≤ 2*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [e,mul_le_mul_of_nonneg_left s z.le]
  have w : 8*((j:ℝ)+l)/(L*t) ≤ 16*t := by
    rw [div_le_iff₀ (mul_pos (res_pos L) ht)]
    linarith only [(div_le_iff₀ (res_pos L)).mp jt,(div_le_iff₀ (res_pos L)).mp (r.trans s)]
  exact (u.shift (hr := z) a hl hj ht).trans (by linarith only [v,w])

theorem Vary.mono (a : Vary b κ) (e : κ ≤ δ) : Vary b δ :=
  fun t ht h => a t ht (e.trans h)

def oscillation (m : ℕ) (b : ZMod L → ℝ) (i : ZMod L) :=
  𝔼 j ∈ range m, |b (i+j)-b i|

omit [NeZero L] in
theorem oscillation_nonneg (m : ℕ) (b : ZMod L → ℝ) (i : ZMod L) :
    0 ≤ oscillation m b i := expect_nonneg fun _ _ => abs_nonneg _

theorem Vary.variation (a : Vary b κ) (hm : 0 < m) (ml : m ≤ L) (ht : 0 < t)
    (p : κ ≤ t) (q : (m:ℝ)/L ≤ t^2) :
    (𝔼 i, oscillation m b i) ≤ 20*t := by
  unfold oscillation
  rw [expect_comm]
  refine expect_le (nonempty_range_iff.mpr hm.ne') fun j hj => ?_
  have e := (mem_range.mp hj).le
  exact a t ht p j (e.trans ml) ((ScalarGrid.coord_mono L e).trans q)

def massInside (b : ZMod L → ℝ) := 𝔼 i, depth (b i)

theorem Vary.smooth (a : Vary b κ) (hm : 0 < m) (ml : m ≤ L) (ht : 0 < t)
    (p : κ ≤ t) (q : (m:ℝ)/L ≤ t^2) :
    massInside (running m 1 b) ≤ massInside b + 20*t := by
  have v := a.variation hm ml ht p q
  unfold massInside
  refine le_trans ?_ (add_le_add le_rfl v)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro i _
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((depth_gap _ _).trans ?_)
  simpa only [running,nsmul_eq_mul,mul_one,expect_sub_distrib,oscillation,
    expect_const (nonempty_range_iff.mpr hm.ne')] using
      abs_expect_le (range m) (fun j => b (i+j)-b i)

theorem ratio (e : k ∣ L) (hk : 0 < k) : ((L/k:ℕ):ℝ)/L = 1/(k:ℝ) := by
  rw [div_eq_div_iff (res_pos L).ne' (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_cancel e

theorem width_pos (e : k ∣ L) (hk : 0 < k) : 0 < L/k :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) e) hk

theorem running_sum (b : ZMod L → ℝ) (e : k ∣ L) (hk : 0 < k)
    (a : i+L/k ≤ L) :
    running (L/k) 1 b i = (k:ℝ)*(Fast.primitive b (i+L/k)-Fast.primitive b i) := by
  rw [Fast.primitive_eq b a,Fast.primitive_eq b ((Nat.le_add_right _ _).trans a),sum_range_add,
    ← sub_div,add_sub_cancel_left,running,expect_eq_sum_div_card,card_range]
  simp only [nsmul_eq_mul,mul_one,Nat.cast_add]
  rw [← mul_div_assoc,div_eq_div_iff (Nat.cast_pos.mpr (width_pos e hk)).ne' (res_pos L).ne']
  have h : (L:ℝ) = ((L/k:ℕ):ℝ)*k := by exact_mod_cast (Nat.div_mul_cancel e).symm
  conv => lhs; rhs; rw [h]
  ring

end
end IceEntropy.Slow
