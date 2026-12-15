module

public import IceEntropy.PlaneClass
import all IceEntropy.PlaneGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {a b l r t : ℝ} {U V : P → ℝ} {Ω : Set P}

theorem slope_integrable (h : Lip a b U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hΩ : μ Ω < ⊤) :
    IntegrableOn (slope U) Ω μ := by
  refine IntegrableOn.of_bound hΩ (measurable_slope (h.loc ha hb)).aestronglyMeasurable
    (max a b) (.of_forall fun p => ?_)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le_max (h.mem ha hb p).1 (h.mem ha hb p).2

private theorem line {f : ℝ → ℝ} (ha : 0 ≤ a) (hr : l < r)
    (h : ∀ x y, |f x - f y| ≤ a*|x-y|) :
    (∫ x in Ioc l r, deriv f x) = f r - f l := by
  have hl : LipschitzWith ⟨a,ha⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact h x y
  rw [← intervalIntegral.integral_of_le hr.le]
  exact (hl.lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub

theorem slope_integral_eq (h : Lip a b U) (g : Lip a b V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : l < r) (ht : 0 < t)
    (hx : ∀ x ∈ Icc l r, U (x,0) = V (x,0) ∧ U (x,t) = V (x,t))
    (hz : ∀ z ∈ Icc 0 t, U (l,z) = V (l,z) ∧ U (r,z) = V (r,z)) :
    (∫ p in Ico l r ×ˢ Ioo 0 t, slope U p ∂μ) = ∫ p in Ico l r ×ˢ Ioo 0 t, slope V p ∂μ := by
  have hf : μ (Ico l r ×ˢ Ioo 0 t) < ⊤ := by
    rw [μ, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have iu := slope_integrable h ha hb hf
  have iv := slope_integrable g ha hb hf
  unfold IntegrableOn μ at iu iv
  unfold μ
  rw [← Measure.prod_restrict] at iu iv ⊢
  apply Prod.ext
  · let F := ContinuousLinearMap.fst ℝ ℝ ℝ
    change F _ = F _
    rw [← F.integral_comp_comm iu, ← F.integral_comp_comm iv,
      integral_prod_symm _ (F.integrable_comp iu), integral_prod_symm _ (F.integrable_comp iv)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hzz
    obtain ⟨el,er⟩ := hz z (Ioo_subset_Icc_self hzz)
    simp only [show ∀ p : P, F p = p.1 from fun _ => rfl, PlaneGradient.slope]
    rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      line ha hr (fun x y => h.x x y z), line ha hr (fun x y => g.x x y z), el, er]
  · let F := ContinuousLinearMap.snd ℝ ℝ ℝ
    change F _ = F _
    rw [← F.integral_comp_comm iu, ← F.integral_comp_comm iv,
      integral_prod _ (F.integrable_comp iu), integral_prod _ (F.integrable_comp iv)]
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hxx
    obtain ⟨el,er⟩ := hx x (Ico_subset_Icc_self hxx)
    simp only [show ∀ p : P, F p = p.2 from fun _ => rfl, PlaneGradient.slope, integral_neg]
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      line hb ht (h.z x), line hb ht (g.z x), el, er]

end
end IceEntropy.PlaneClass
