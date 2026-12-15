module

public import IceEntropy.SlowPrimitive

/-! With the slow period as unit length, the forcing reduces to a step reward and an error from the wash and the small linear ramp. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
noncomputable section

variable {L N l T d : ℕ} [NeZero L] [NeZero N] {σ τ : ℕ → Bool}
  {c g ζ δ η ε C : ℝ} {U V : Flow (Space L N)}
  {i h : ℕ} {R : ℝ → ℝ → ℝ} {F M W Z : LogGeometry.P → ℝ} {A : Flow (ZMod (L*N))}

def dataError (L l : ℕ) (c g : ℝ) := 5*(|c|+|g|)*(l/(L:ℝ))+|g|

omit [NeZero N] in
theorem ramp_linear (i : ℕ) (a v : ℝ) (p : ZMod N) :
    ramp i a v p = a*Fast.test N i p-v*p.val := by
  simp only [ramp,Fast.test,zero_mul,sub_zero]
  split <;> ring

theorem washed_gap (L N : ℕ) [NeZero L] [NeZero N] (hl : 0 < l) (c g : ℝ) :
    gap (signal L N l c g) (fun p => (L*c)*Fast.test (L*N) (edge L N) p) ≤
      5*(|c|+|g|)*l+L*|g| := by
  apply (gap_triangle _ (ramp (edge L N) (L*c) (g/N)) _).trans
  apply add_le_add
  · rw [← vertical_gap N]
    exact data_ramp_gap _ _ hl _ _
  refine expect_le univ_nonempty fun p _ => ?_
  rw [ramp_linear,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_div,
    abs_of_pos (res_pos N),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.val)]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.val_lt.le) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul]
  have := res_pos N
  field_simp

theorem gain_close (hl : 0 < l) (b : ∀ x, |A.b 0 x| ≤ 1/2) (c g : ℝ) :
    |gain A (signal L N l c g)/L - c*Fast.primitive (A.b 0) (edge L N)| ≤ dataError L l c g := by
  have e := Localize.dot_gap (signal L N l c g) (fun p => L*c*Fast.test (L*N) (edge L N) p)
    (A.b 0) b
  have q := e.trans ((mul_le_of_le_one_left (gap_nonneg _ _) (by norm_num)).trans
    (washed_gap L N hl c g))
  have comm (f) : dot (A.b 0) f = dot f (A.b 0) := by simp [dot,mul_comm]
  rw [dot_sub,comm,comm (fun p => _),dot_scale] at q
  rw [show gain A (signal L N l c g)/L - c*Fast.primitive (A.b 0) (edge L N) =
    (dot (signal L N l c g) (A.b 0) - L*c * dot (Fast.test (L*N) (edge L N)) (A.b 0))/L by
      rw [Fast.primitive,sub_div,mul_assoc (L:ℝ),mul_div_cancel_left₀ _ (res_pos L).ne']
      rfl,abs_div,abs_of_pos (res_pos L)]
  exact (div_le_div_of_nonneg_right q (res_pos L).le).trans_eq (by
    rw [dataError,add_div,mul_div_cancel_left₀ _ (res_pos L).ne',mul_div_assoc])

theorem net_units (A : Flow (ZMod (L*N))) (σ : ℕ → Bool) (T : ℕ) (f : ZMod (L*N) → ℝ) :
    net N A σ T f/L = gain A f/L - energy A σ T/↑(L*N) := by
  rw [net,sub_div,Nat.cast_mul]
  ring

end
end IceEntropy.Slow
