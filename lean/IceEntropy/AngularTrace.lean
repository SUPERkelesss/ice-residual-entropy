module

public import IceEntropy.AngularPrimitive
public import IceEntropy.AngularAnchor
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Pointwise representatives of the angular slopes. The anchor
repairs the exceptional set without changing any interval integral. -/

@[expose] public section
namespace IceEntropy.AngularTrace
open MeasureTheory Set Filter
noncomputable section

variable {h : ℝ → ℝ} {K b u v : ℝ} {hK : 0 ≤ K}

theorem derivative (hl : LipschitzWith ⟨K,hK⟩ h) :
    Measurable (deriv h) ∧ (∀ x, |deriv h x| ≤ K) ∧
    ∀ s t, h t - h s = ∫ x in s..t, deriv h x := by
  refine ⟨measurable_deriv h, fun x => ?_, fun s t => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (x₀ := x) hl
  · have ha : AbsolutelyContinuousOnInterval h s t :=
      hl.lipschitzOnWith.absolutelyContinuousOnInterval
    exact ha.integral_deriv_eq_sub.symm

theorem representatives (hk : 0 < K) (hb : 0 < b) (hl : LipschitzWith ⟨K,hk.le⟩ h)
    (hae : ∀ᵐ s ∂volume.restrict (Icc u v), |s*deriv h s - h s| ≤ b)
    (margin : ∀ s ∈ Icc u v, |h s| < K*|s|+b) :
    ∃ p q : ℝ → ℝ, Measurable p ∧ Measurable q ∧
      (∀ s ∈ Icc u v, |p s| ≤ K ∧ |q s| ≤ b ∧ s*p s - q s = h s) ∧
      p =ᵐ[volume.restrict (Icc u v)] deriv h ∧
      ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, h t - h s = ∫ x in s..t, p x := by
  classical
  obtain ⟨md,bd,ftc⟩ := derivative hl
  let j := fun s => s*deriv h s - h s
  let A := {s | |j s| ≤ b}
  have mj : Measurable j := (measurable_id.mul md).sub hl.continuous.measurable
  have ma : MeasurableSet A :=
    measurableSet_le (continuous_id.abs.measurable.comp mj) measurable_const
  let p := A.piecewise (deriv h) (AngularAnchor.P K b h)
  let q := A.piecewise j (AngularAnchor.Q K b h)
  have eq : p =ᵐ[volume.restrict (Icc u v)] deriv h := by
    filter_upwards [hae] with s hs
    exact piecewise_eq_of_mem _ _ _ (show s ∈ A from hs)
  refine ⟨p,q,md.piecewise ma (AngularAnchor.measurable_P _ _ hl.continuous),
    mj.piecewise ma (AngularAnchor.measurable_Q _ _ hl.continuous),?_,eq,?_⟩
  · intro s hs
    by_cases he : s ∈ A
    · simp only [p,q,piecewise_eq_of_mem _ _ _ he]
      exact ⟨bd s,he,by unfold j; ring⟩
    · obtain ⟨δ,hδ,anchor⟩ := AngularAnchor.anchor hk hb hl.continuous margin
      obtain ⟨line,lp,lq⟩ := anchor s hs
      simp only [p,q,piecewise_eq_of_notMem _ _ _ he]
      exact ⟨by linarith,by linarith,line⟩
  · intro s hs t ht
    rw [ftc]
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [ae_imp_of_ae_restrict eq] with x hx
      intro hst
      exact (hx ⟨hs.1.trans hst.1.le,hst.2.trans ht.2⟩).symm
    · filter_upwards [ae_imp_of_ae_restrict eq] with x hx
      intro hts
      exact (hx ⟨ht.1.trans hts.1.le,hts.2.trans hs.2⟩).symm

end
end IceEntropy.AngularTrace
