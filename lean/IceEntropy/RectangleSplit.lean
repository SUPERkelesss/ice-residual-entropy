module

public import IceEntropy.RectangleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

/-! Additivity across vertical cuts. Closed rectangles can share
endpoints in the horizontal integral since Lebesgue measure has no atoms. -/

@[expose] public section
namespace IceEntropy.RectangleSplit
open MeasureTheory RectangleAverage Set
noncomputable section

variable {l x y r t : ℝ} {f : Field2}

theorem split_two (hl : l ≤ x) (hr : x ≤ r) (hf : IntegrableOn f (box l r t) μ) :
    (∫ p in box l r t, f p ∂μ) =
      (∫ p in box l x t, f p ∂μ) + (∫ p in box x r t, f p ∂μ) := by
  have h₁ := hf.mono_set (show box l x t ⊆ box l r t from
    prod_mono (Icc_subset_Icc le_rfl hr) (Subset.refl _))
  have h₂ := hf.mono_set (show box x r t ⊆ box l r t from
    prod_mono (Icc_subset_Icc hl le_rfl) (Subset.refl _))
  unfold box μ
  rw [setIntegral_prod f hf, setIntegral_prod f h₁, setIntegral_prod f h₂]
  unfold IntegrableOn box μ at h₁ h₂
  rw [← Measure.prod_restrict] at h₁ h₂
  simp only [integral_Icc_eq_integral_Ioc (x := l), integral_Icc_eq_integral_Ioc (x := x)]
  rw [← intervalIntegral.integral_of_le (hl.trans hr),
    ← intervalIntegral.integral_of_le hl, ← intervalIntegral.integral_of_le hr]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr h₁.integral_prod_left)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr h₂.integral_prod_left)).symm

theorem split_three (hl : l < x) (hm : x < y) (hr : y < r) (ht : 0 < t)
    (hf : IntegrableOn f (box l r t) μ) :
    (∫ p in box l r t, f p ∂μ) / t =
      (x-l)*avg l x t f + (y-x)*avg x y t f + (r-y)*avg y r t f := by
  have h₁ := hf.mono_set (show box l y t ⊆ box l r t from
    prod_mono (Icc_subset_Icc le_rfl hr.le) (Subset.refl _))
  have scale (a b : ℝ) (hab : a < b) :
      (b-a)*avg a b t f = (∫ p in box a b t, f p ∂μ) / t := by
    have h := sub_pos.mpr hab
    unfold avg
    field_simp
  rw [split_two (hl.trans hm).le hr.le hf,split_two hl.le hm.le h₁,
    scale _ _ hl,scale _ _ hm,scale _ _ hr,add_div,add_div]

end
end IceEntropy.RectangleSplit
