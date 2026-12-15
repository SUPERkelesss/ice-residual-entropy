module

public import IceEntropy.PlaneClass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The bottom trace and the vertical slope determine a Lipschitz height
on a strip, including both horizontal endpoints. -/

public section
namespace IceEntropy.PlaneClass
open PlaneGradient LogGeometry MeasureTheory SlabIntegral Set Filter

variable {U V : P → ℝ} {a b l r t : ℝ}

private theorem line_integral (hU : Lip a b U) (hb : 0 ≤ b) (x z : ℝ) (hz : 0 ≤ z) :
    (∫ s in Ioo 0 z, (slope U (x,s)).2) = -(U (x,z) - U (x,0)) := by
  have hl : LipschitzWith ⟨b,hb⟩ (fun s => U (x,s)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq]
    exact hU.z x s t
  have ha : AbsolutelyContinuousOnInterval (fun s => U (x,s)) 0 z :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  simp only [PlaneGradient.slope]
  rw [integral_neg, ← ha.integral_deriv_eq_sub, intervalIntegral.integral_of_le hz,
    integral_Ioc_eq_integral_Ioo]

variable (hU : Lip a b U) (hV : Lip a b V) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hl : l < r) (h0 : ∀ x ∈ Ico l r, U (x,0) = V (x,0))
include hU hV ha hb hl h0

theorem eq_at_height {z : ℝ} (hz : 0 ≤ z)
    (hs : ∀ᵐ p ∂μ.restrict (Ico l r ×ˢ Ioo 0 z), (slope U p).2 = (slope V p).2) :
    ∀ x ∈ Icc l r, U (x,z) = V (x,z) := by
  have hu := ((hU.loc ha hb).comp (.prodMk_right z)).continuous
  have hv := ((hV.loc ha hb).comp (.prodMk_right z)).continuous
  have he : (fun x => U (x,z)) =ᵐ[volume.restrict (Ioo l r)] (fun x => V (x,z)) := by
    rw [← Measure.prod_restrict] at hs
    have hf := Measure.ae_ae_of_ae_prod hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hf,
      ae_restrict_mem measurableSet_Ioo] with x hx hxr
    have hi : (∫ s in Ioo 0 z, (slope U (x,s)).2) =
        ∫ s in Ioo 0 z, (slope V (x,s)).2 := integral_congr_ae hx
    rw [line_integral hU hb x z hz, line_integral hV hb x z hz,
      h0 x (Ioo_subset_Ico_self hxr)] at hi
    exact sub_left_inj.mp (neg_injective hi)
  have eq := Measure.eqOn_open_of_ae_eq he isOpen_Ioo hu.continuousOn hv.continuousOn
  intro x hx
  exact closure_minimal (show Ioo l r ⊆ {y | U (y,z) = V (y,z)} from fun _ h => eq h)
    (isClosed_eq hu hv) (by rwa [closure_Ioo hl.ne])

theorem eq_on_strip
    (hs : ∀ᵐ p ∂μ.restrict (Ico l r ×ˢ Ioi 0), (slope U p).2 = (slope V p).2) :
    ∀ x ∈ Icc l r, ∀ z : ℝ, 0 ≤ z → U (x,z) = V (x,z) := by
  intro x hx z hz
  have hsub : Ico l r ×ˢ Ioo 0 z ⊆ Ico l r ×ˢ Ioi (0 : ℝ) :=
    fun _ hp => ⟨hp.1,hp.2.1⟩
  exact eq_at_height hU hV ha hb hl h0 hz
    (ae_restrict_of_ae_restrict_of_subset hsub hs) x hx

theorem eq_on_rectangle
    (hs : ∀ᵐ p ∂μ.restrict (Ico l r ×ˢ Ioo 0 t), (slope U p).2 = (slope V p).2) :
    ∀ x ∈ Icc l r, ∀ z ∈ Icc 0 t, U (x,z) = V (x,z) := by
  intro x hx z hz
  have hsub : Ico l r ×ˢ Ioo 0 z ⊆ Ico l r ×ˢ Ioo 0 t :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans_le hz.2⟩
  exact eq_at_height hU hV ha hb hl h0 hz.1
    (ae_restrict_of_ae_restrict_of_subset hsub hs) x hx

end IceEntropy.PlaneClass
