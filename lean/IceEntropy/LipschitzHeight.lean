module

public import IceEntropy.HeightAverage
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Coordinate slope bounds imply the measurable primitive identities on every line. -/

@[expose] public section
namespace IceEntropy.LipschitzHeight
open CornerScaling HeightAverage MeasureTheory Set Filter
open scoped NNReal
noncomputable section

variable (U : Height)
  (hx : ∀ x y z, x ≤ y → 0 ≤ U y z - U x z ∧ U y z - U x z ≤ (y-x)/2)
  (hz : ∀ x z t, |U x z - U x t| ≤ |z-t|)

include hx in
theorem horizontal_lip (z : ℝ) : LipschitzWith (1/2) (fun x => U x z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (hx x y z h).1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(hx x y z h).2]
  · rw [abs_of_nonneg (hx y x z h).1, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(hx y x z h).2]

include hz in
theorem vertical_lip (x : ℝ) : LipschitzWith 1 (U x) := by
  apply LipschitzWith.of_dist_le_mul
  intro z t
  simpa [Real.dist_eq] using hz x z t

include hx hz in
theorem joint : Continuous U.uncurry := by
  suffices LipschitzWith 2 U.uncurry from this.continuous
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,z⟩ ⟨y,t⟩
  rw [Prod.dist_eq]
  simp only [Function.uncurry, NNReal.coe_ofNat]
  have h := (horizontal_lip U hx z).dist_le_mul x y
  have g := (vertical_lip U hz y).dist_le_mul z t
  norm_num at h g
  linarith [dist_triangle (U x z) (U y z) (U y t), le_max_left (dist x y) (dist z t),
    le_max_right (dist x y) (dist z t), dist_nonneg (x := x) (y := y)]

private theorem integral {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {l r : ℝ} (hl : l ≤ r) : (∫ x in Icc l r, deriv f x) = f r - f l := by
  have ha : AbsolutelyContinuousOnInterval f l r :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [← ha.integral_deriv_eq_sub, intervalIntegral.integral_of_le hl,
    integral_Icc_eq_integral_Ioc]

include hx hz in
theorem primitive : Primitive U (fun p => deriv (fun x => U x p.2) p.1)
    (fun p => -deriv (U p.1) p.2) := by
  have hc := joint U hx hz
  constructor
  · have hs : Continuous (Function.uncurry (fun z x => U x z)) :=
      hc.comp continuous_swap
    exact (measurable_deriv_with_param hs).comp measurable_swap
  · exact (measurable_deriv_with_param hc).neg
  · rintro ⟨x,z⟩
    have hmono : Monotone (fun x => U x z) := fun i j h => sub_nonneg.mp (hx i j z h).1
    have hb := norm_deriv_le_of_lipschitz (x₀ := x) (horizontal_lip U hx z)
    have hj := norm_deriv_le_of_lipschitz (x₀ := z) (vertical_lip U hz x)
    norm_num [Real.norm_eq_abs] at hb hj
    refine ⟨⟨hmono.deriv_nonneg, (abs_le.mp hb).2⟩, ?_⟩
    exact abs_le.mp (by rw [abs_neg]; exact hj)
  · intro x t ht
    simpa [abs_of_nonneg ht] using hz x t 0
  · intro l r hl
    exact Eventually.of_forall fun z _ => integral (horizontal_lip U hx z) hl.le
  · intro t ht
    filter_upwards with x
    rw [integral_neg, integral (vertical_lip U hz x) ht.le, neg_sub]

end
end IceEntropy.LipschitzHeight
