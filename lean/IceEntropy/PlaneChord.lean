module

public import IceEntropy.PlaneClass
import all IceEntropy.PlaneGradient
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry PlaneGradient AngularDomination
noncomputable section

variable {a b l r : ℝ} {U L : P → ℝ}

theorem row_integrable (m : Material a b L) (h : Lip a b U) (l r z : ℝ) :
    IntegrableOn (fun x => cost L U (x,z)) (Ico l r) := by
  obtain ⟨B,hB⟩ := (LogLocal.compact_rect a b).exists_bound_of_continuousOn m.cont.continuousOn
  exact IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    ((measurable_cost m h).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    B (.of_forall fun x => hB _ (h.mem m.x.le m.z.le (x,z)))

theorem chord_row (m : Material a b L)
    (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
    (h : Lip a b U) (hl : l < r) (z k : ℝ)
    (diff : U (r,z)-U (l,z) = k*(r-l)) :
    (r-l)*L (k,0) ≤ ∫ x in Ico l r, cost L U (x,z) := by
  let f := fun x => slope U (x,z)
  have hm : ∀ x, f x ∈ rect a b := fun x => h.mem m.x.le m.z.le (x,z)
  have hf : volume (Ico l r) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hp : volume (Ico l r) ≠ 0 := by
    rw [Real.volume_Ico]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)).ne'
  have hi : IntegrableOn f (Ico l r) := by
    have hf' : Measurable f := (measurable_slope (h.loc m.x.le m.z.le)).comp
      (measurable_id.prodMk measurable_const)
    refine IntegrableOn.of_bound hf hf'.aestronglyMeasurable (max a b)
      (.of_forall fun x => ?_)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le_max (hm x).1 (hm x).2
  let q := ⨍ x in Ico l r, f x
  have hq : q ∈ rect a b := m.convex.1.set_average_mem
    (LogLocal.compact_rect a b).isClosed hp hf.ne (.of_forall hm) hi
  have hj : L q ≤ ⨍ x in Ico l r, cost L U (x,z) :=
    m.convex.map_set_average_le m.cont.continuousOn (LogLocal.compact_rect a b).isClosed
      hp hf.ne (.of_forall hm) hi (row_integrable m h l r z)
  have hlen : volume.real (Ico l r) = r-l := by
    rw [Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hl.le)]
  have hx : q.1 = k := by
    let F := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hlip : LipschitzWith ⟨a,m.x.le⟩ (fun x => U (x,z)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      exact h.x x y z
    change F (⨍ x in Ico l r, f x) = k
    rw [setAverage_eq,hlen,map_smul,← F.integral_comp_comm hi,smul_eq_mul]
    change (r-l)⁻¹ * (∫ x in Ico l r, deriv (fun t => U (t,z)) x) = k
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hl.le,
      hlip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      diff,mul_comm k,inv_mul_cancel_left₀ (sub_pos.mpr hl).ne']
  have hr : (q.1,-q.2) ∈ rect a b := ⟨hq.1,by simpa using hq.2⟩
  have hc := m.convex.2 hq hr (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he : (1/2:ℝ) • q + (1/2:ℝ) • (q.1,-q.2) = (k,0) := by
    ext <;> simp [hx]
    ring
  rw [he, even q hq,smul_eq_mul,show (1/2:ℝ)*L q + 1/2*L q = L q by ring] at hc
  rw [setAverage_eq,hlen,smul_eq_mul] at hj
  exact (le_inv_mul_iff₀ (sub_pos.mpr hl)).mp (hc.trans hj)

end
end IceEntropy.PlaneClass
