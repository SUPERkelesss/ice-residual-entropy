module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Recover the angular vertical slope bound from differences based
at height one. Only positive increments of height are used. -/

@[expose] public section
namespace IceEntropy.HomogeneousSlope
open Filter Topology MeasureTheory Set
open scoped NNReal

variable {U : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {B s : ℝ} {A : ℝ≥0}

theorem vertical_derivative (hd : DifferentiableAt ℝ h s) :
    HasDerivAt (fun z => z * h (s/z)) (h s - s * deriv h s) 1 := by
  have hdiv : HasDerivAt (fun z => s/z) (-s) 1 := by
    simpa using! (hasDerivAt_const (1:ℝ) s).div (hasDerivAt_id' (1:ℝ)) one_ne_zero
  have hh : HasDerivAt h (deriv h s) (s/1) := by simpa using hd.hasDerivAt
  have ht := (hasDerivAt_id' (1:ℝ)).mul (hh.comp (1:ℝ) hdiv)
  simpa [Function.comp_def,sub_eq_add_neg,mul_comm] using! ht

theorem pointwise (hd : DifferentiableAt ℝ h s)
    (hom : ∀ z, 0 < z → U s z = z*h (s/z))
    (vert : ∀ z, 0 < z → |U s z - U s 1| ≤ B*|z-1|) :
    |s * deriv h s - h s| ≤ B := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (1:ℝ))).mp
    ((vertical_derivative hd).hasDerivWithinAt (s := Ioi 1))
  rw [abs_sub_comm]
  apply le_of_tendsto ht.abs
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 1 < z at hz
  have hp := zero_lt_one.trans hz
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz.ne'))]
  simpa only [hom _ hp,hom _ zero_lt_one] using vert z hp

theorem ae_bound (hl : LipschitzWith A h)
    (hom : ∀ s z, 0 < z → U s z = z*h (s/z))
    (vert : ∀ s z, 0 < z → |U s z - U s 1| ≤ B*|z-1|) :
    ∀ᵐ s : ℝ, |s * deriv h s - h s| ≤ B := by
  filter_upwards [hl.ae_differentiableAt] with s hs
  exact pointwise hs (hom s) (vert s)

end IceEntropy.HomogeneousSlope
