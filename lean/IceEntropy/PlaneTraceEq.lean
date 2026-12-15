module

public import IceEntropy.PlaneClass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos

public section
namespace IceEntropy.PlaneClass
open Set MeasureTheory LogGeometry SlabIntegral PlaneGradient

variable {a b w : ℝ} {U V : P → ℝ}

private theorem row_increment (h : Lip a b U) (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    (∫ s in Ico 0 x, (slope U (s,z)).1) = U (x,z) - U (0,z) := by
  have lip : LipschitzWith ⟨a,ha⟩ (fun s => U (s,z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    exact h.x s t z
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

theorem trace_eq (h : Lip a b U) (g : Lip a b V) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hw : 0 < w)
    (hs : ∀ᵐ p ∂μ.restrict (cell w), (slope U p).1 = (slope V p).1) :
    ∀ x ∈ Icc 0 w, ∀ z, 0 ≤ z → U (x,z)-U (0,z) = V (x,z)-V (0,z) := by
  intro x hx z hz
  rw [cell,← Measure.prod_restrict] at hs
  have hf := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)
  have he : (fun y => U (x,y)-U (0,y)) =ᵐ[volume.restrict (Ioi 0)]
      (fun y => V (x,y)-V (0,y)) := by
    filter_upwards [hf] with y hy
    rw [← row_increment h ha hx.1,← row_increment g ha hx.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ico_subset_Ico_right hx.2) hy)
  have cont {W : P → ℝ} (hw : Lip a b W) : Continuous (fun y => W (x,y)-W (0,y)) :=
    ((hw.loc ha hb).comp (.prodMk_left x)).continuous.sub
      ((hw.loc ha hb).comp (.prodMk_left 0)).continuous
  have eq := Measure.eqOn_open_of_ae_eq he isOpen_Ioi (cont h).continuousOn (cont g).continuousOn
  exact closure_minimal (show Ioi 0 ⊆ {y | U (x,y)-U (0,y) = V (x,y)-V (0,y)}
    from fun _ hy => eq hy) (isClosed_eq (cont h) (cont g)) (by rw [closure_Ioi]; exact hz)

end IceEntropy.PlaneClass
