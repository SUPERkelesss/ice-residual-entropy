module

public import IceEntropy.PlaneGradientSum
import all IceEntropy.PlaneGradient
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Ring

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient AngularDomination
noncomputable section

variable {a b l r t : ℝ} {U V L : P → ℝ} {q : P}

def affine (q : P) (c : ℝ) (p : P) := p.1*q.1 - p.2*q.2 + c

theorem affine_lip (hq : q ∈ rect a b) (c : ℝ) : Lip a b (affine q c) := by
  constructor
  · intro x y z
    rw [show affine q c (x,z) - affine q c (y,z) = q.1*(x-y) by simp only [affine]; ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hq.1 (abs_nonneg _)
  · intro x y z
    rw [show affine q c (x,y) - affine q c (x,z) = -q.2*(y-z) by simp only [affine]; ring,
      abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)

theorem slope_affine (q : P) (c : ℝ) (p : P) : slope (affine q c) p = q := by
  simp [PlaneGradient.slope, affine]

theorem affine_min (m : Material a b L) (h : Lip a b U) (g : Lip a b V)
    (hr : l < r) (ht : 0 < t)
    (hx : ∀ x ∈ Icc l r, U (x,0) = V (x,0) ∧ U (x,t) = V (x,t))
    (hz : ∀ z ∈ Icc 0 t, U (l,z) = V (l,z) ∧ U (r,z) = V (r,z))
    (hs : ∀ p, slope U p = q) :
    energy L (Ico l r ×ˢ Ioo 0 t) U ≤ energy L (Ico l r ×ˢ Ioo 0 t) V := by
  let Ω := Ico l r ×ˢ Ioo 0 t
  have hf : μ Ω < ⊤ := by
    unfold Ω μ
    rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hp : μ Ω ≠ 0 := by
    unfold Ω μ
    rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)).ne'
      (ENNReal.ofReal_pos.mpr ht).ne'
  have he : (⨍ p in Ω, slope V p ∂μ) = ⨍ p in Ω, slope U p ∂μ := by
    rw [setAverage_eq, setAverage_eq, slope_integral_eq h g m.x.le m.z.le hr ht hx hz]
  have hj := m.convex.map_set_average_le m.cont.continuousOn
    (LogLocal.compact_rect a b).isClosed hp hf.ne
    (.of_forall (g.mem m.x.le m.z.le)) (slope_integrable g m.x.le m.z.le hf) (bounded_energy m g hf)
  rw [he] at hj
  have hv : (⨍ p in Ω, L (slope U p) ∂μ) ≤ ⨍ p in Ω, L (slope V p) ∂μ := by
    simpa only [hs, setAverage_const hp hf.ne] using hj
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at hv
  exact le_of_mul_le_mul_left hv (inv_pos.mpr (ENNReal.toReal_pos hp hf.ne))

end
end IceEntropy.PlaneClass
