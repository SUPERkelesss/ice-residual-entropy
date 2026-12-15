module

public import IceEntropy.LagComparison

/-! A common quadratic regularization makes the projected traces of two different stacks close. Apply the surface tie once at each adjusted potential. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N l T d : ℕ} [NeZero L] [NeZero N] {σ τ : ℕ → Bool}
  {c g ζ δ η ε C : ℝ} {U V : Flow (Space L N)}

def traceCap (L : ℕ) (c g ζ : ℝ) := 2*size L c g + 2*ζ*1

theorem adjusted {z : 0 ≤ ζ} (hl : 0 < l)
    (u : reference L N l T d σ c g ζ z U) :
    Budget N (X L N) (Y L N) (traceCap L c g ζ)
      (data L N l c g - (regularizer (part N) ζ z).grad (U.b 0)) := by
  apply (blocks L N).budget z _ u.1.base
  exact (data_budget hl _ _).mono (by
    unfold size; linarith only [show 0 ≤ (L:ℝ)*(|c|+|g|) by positivity])

theorem grad_dot (z : 0 ≤ ζ) (u v : Space L N → ℝ) :
    dot ((regularizer (part N) ζ z).grad u) v = 2*ζ*dot (profile u) (profile v) := by
  have e : (regularizer (part N) ζ z).grad u =
      fun p => (2*ζ)*profile u (part N p) := by funext p; rw [regularizer_grad,project_profile]
  rw [e,dot_scale,via_profile]

theorem tilted {z : 0 ≤ ζ} (hl : 0 < l)
    (a : Rules N (X L N) (Y L N) T d (traceCap L c g ζ) η)
    (u : reference L N l T d σ c g ζ z U) (v : reference L N l T d τ c g ζ z V) :
    net N V (stretch d τ) T (data L N l c g) - 2*ζ*dot (profile (U.b 0)) (profile (V.b 0)) ≤
      net N U (stretch d σ) T (data L N l c g) - 2*ζ*dot (profile (U.b 0)) (profile (U.b 0)) + η := by
  have e := (abs_sub_le_iff.mp (a.tie τ σ (adjusted hl u))).1
  unfold reference at u
  rw [u.realize] at e
  have h := (v.1.le_optimum N _).trans (sub_le_iff_le_add'.mp e)
  rw [net_adjust,net_adjust,grad_dot,grad_dot] at h
  exact h

theorem same_trace {z : 0 ≤ ζ} (hl : 0 < l)
    (a : Rules N (X L N) (Y L N) T d (traceCap L c g ζ) η)
    (u : reference L N l T d σ c g ζ z U) (v : reference L N l T d τ c g ζ z V) :
    ζ*(𝔼 i, (profile (U.b 0) i-profile (V.b 0) i)^2) ≤ η := by
  have e (f g : ZMod L → ℝ) : (𝔼 i, (f i-g i)^2) =
      dot f f - dot f g - dot g f + dot g g := by
    simp only [dot,← expect_sub_distrib,← expect_add_distrib]
    exact expect_congr rfl fun _ _ => by ring
  rw [e]
  linarith only [tilted hl a u v,tilted hl a v u]

theorem close_trace (z : 0 < ζ) (hl : 0 < l) (hd : 0 < δ) (n : η ≤ ζ*δ^2)
    (a : Rules N (X L N) (Y L N) T d (traceCap L c g ζ) η)
    (u : reference L N l T d σ c g ζ z.le U) (v : reference L N l T d τ c g ζ z.le V) :
    gap (profile (U.b 0)) (profile (V.b 0)) ≤ 2*δ := by
  have p := (mul_le_mul_iff_right₀ z).mp ((same_trace hl a u v).trans n)
  have e (x : ℝ) : δ*|x| ≤ x^2+δ^2 := by nlinarith [sq_nonneg (|x|-δ),sq_abs x]
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [gap,mul_expect]
  refine (expect_le_expect fun _ _ => e _).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  linarith only [p]

end
end IceEntropy.Slow
