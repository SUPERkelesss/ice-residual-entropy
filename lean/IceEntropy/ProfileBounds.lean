module

public import IceEntropy.AngularRays
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A uniformly interior central chart for the sawtooth profile.
All derivative bounds use the total Lean derivative, hence also hold
at exceptional points where the derivative is defined to be zero. -/

@[expose] public section
namespace IceEntropy.ProfileBounds
open AngularRays Set
noncomputable section

variable {h : ℝ → ℝ}

theorem lipschitz (hs : Slopes h) : LipschitzWith (1/2) h := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  norm_num
  rcases le_total x y with hxy | hyx
  · obtain ⟨l,u⟩ := hs x y hxy
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp l)),abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · obtain ⟨l,u⟩ := hs y x hyx
    rw [abs_of_nonneg l,abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith

theorem derivative (hs : Slopes h) (s : ℝ) :
    0 ≤ deriv h s ∧ deriv h s ≤ 1/2 := by
  have hm : Monotone h := fun x y hxy => sub_nonneg.mp (hs x y hxy).1
  have hn := norm_deriv_le_of_lipschitz (x₀ := s) (lipschitz hs)
  norm_num [Real.norm_eq_abs] at hn
  exact ⟨hm.deriv_nonneg,(le_abs_self _).trans hn⟩

theorem height (hs : Slopes h) (s : ℝ) : |h s-h 0| ≤ 1/2 * |s| := by
  have he := (lipschitz hs).dist_le_mul s 0
  simpa [Real.dist_eq] using he

theorem deviation (hs : Slopes h) (s : ℝ) :
    |s * deriv h s - h s - (-h 0)| ≤ |s| := by
  obtain ⟨l,u⟩ := derivative hs s
  rw [show s * deriv h s - h s - (-h 0) = s * deriv h s - (h s-h 0) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg l]
  linarith [height hs s,mul_le_mul_of_nonneg_left u (abs_nonneg s)]

theorem central (hs : Slopes h) (hb : Bounds h) (hd : -h 0 < 1) :
    ∃ r > (0 : ℝ), ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ s ∈ Icc (-r) r,
      |s * deriv h s - h s| ≤ b ∧ |h s| < (1/2)*|s|+b := by
  have hz : h 0 ≤ 0 := (hb 0).2.trans (min_le_right _ _)
  refine ⟨(1+h 0)/2,by linarith,(1-h 0)/2,by linarith,by linarith,?_⟩
  intro s hmem
  have hr := abs_le.mpr hmem
  have hq := deviation hs s
  have hp := height hs s
  rw [abs_le] at hq hp
  constructor
  · rw [abs_le]
    constructor <;> linarith [hq.1,hq.2]
  · rw [abs_lt]
    constructor <;> linarith [hp.1,hp.2]

end
end IceEntropy.ProfileBounds
