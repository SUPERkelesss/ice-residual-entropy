module

public import IceEntropy.AngularRays
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Two parts of PC §4. The blow-up construction linking the bottom
profile to an angular chart is a separate analytic step. -/

public section
namespace IceEntropy.TentExclusion
open MeasureTheory Set

/-- The three heights at -2, 0 and 2 exclude even a single chart. -/
theorem exclude {h : ℝ → ℝ}
    (hb : ∀ s, max s 0 / 2 - 1/2 ≤ h s ∧ h s ≤ max s 0 / 2)
    (hn : ∀ s, 0 ≤ h s) (ha : AngularRays.Angular h (-2) 2) : False := by
  obtain ⟨p,q,rep⟩ := AngularRays.affine (by norm_num) ha
  have h₀ := (hb 0).2
  have h₂ := (hb 2).1
  norm_num at h₀ h₂
  linarith [hn (-2), rep (-2) (by norm_num), rep 0 (by norm_num), rep 2 (by norm_num)]

/-- Positive heights exclude a horizontal tangent by the right chord.
The left chord at every remaining differentiability point is then
forced to saturate the Lipschitz bound. -/
theorem tent {f : ℝ → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ (Icc 0 (1/4)) f)
    (hm : AntitoneOn f (Icc 0 (1/4)))
    (hl : LipschitzOnWith (1/2) f (Icc 0 (1/4)))
    (h₀ : f 0 = a) (he : f (1/4) = 0)
    (hd : ∀ᵐ x ∂volume.restrict (Icc 0 (1/4)),
      HasDerivAt f 0 x ∨ HasDerivAt f (-1/2) x) :
    EqOn f (fun x => max (a - x/2) 0) (Icc 0 (1/4)) := by
  refine Measure.eqOn_Icc_of_ae_eq (by norm_num) (μ := volume) ?_ hl.continuousOn ?_
  · filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with x dx hx
    have hzero : (0 : ℝ) ∈ Icc 0 (1/4) := by norm_num
    have hend : (1/4 : ℝ) ∈ Icc 0 (1/4) := by norm_num
    have hn : 0 ≤ f x := he ▸ hm hx hend hx.2
    have lower : a - x/2 ≤ f x := by
      have h := hl.dist_le_mul x hx 0 hzero
      rw [Real.dist_eq, Real.dist_eq, h₀, sub_zero, abs_of_nonneg hx.1] at h
      norm_num at h
      linarith [neg_le_abs (f x - a)]
    refine le_antisymm ?_ (max_le lower hn)
    rcases hn.eq_or_lt with hz|hp
    · exact hz ▸ le_max_right _ _
    apply le_trans _ (le_max_left _ _)
    rcases hx.1.eq_or_lt with rfl|hx₀
    · simp [h₀]
    have hx₁ : x < 1/4 := hx.2.lt_of_ne (by rintro rfl; linarith)
    rcases dx with dx|dx
    · have h := hf.le_slope_of_hasDerivAt hx hend hx₁ dx
      rw [slope_def_field, he, le_div_iff₀ (sub_pos.mpr hx₁)] at h
      linarith
    · have h := hf.slope_le_of_hasDerivAt hzero hx hx₀ dx
      rw [slope_def_field, h₀, sub_zero, div_le_iff₀ hx₀] at h
      linarith
  · exact (continuous_const.sub (continuous_id.div_const 2) |>.max continuous_const).continuousOn

end IceEntropy.TentExclusion
