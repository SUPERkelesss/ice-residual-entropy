module

public import IceEntropy.TentExclusion
public import Mathlib.Analysis.BoundedVariation

/-! PC §4. A chart for the putative tent would contradict angular
rigidity. Consequently intermediate slopes occur on a set of positive
Lebesgue measure and can be selected outside any prescribed null set. -/

@[expose] public section
namespace IceEntropy.TentProfile
open Set MeasureTheory Filter Topology
noncomputable section

/-- The geometric input relating a tent profile to its blow-up. -/
def TentChart (f : ℝ → ℝ) (a : ℝ) : Prop :=
  EqOn f (fun x => max (a - x/2) 0) (Icc 0 (1/4)) →
    ∃ h : ℝ → ℝ, (∀ s, max s 0 / 2 - 1/2 ≤ h s ∧ h s ≤ max s 0 / 2) ∧
      (∀ s, 0 ≤ h s) ∧ AngularRays.Angular h (-2) 2

variable {f : ℝ → ℝ} {a : ℝ}

theorem ae_slope (hm : AntitoneOn f (Icc 0 (1/4)))
    (hl : LipschitzOnWith (1/2) f (Icc 0 (1/4))) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (1/4)),
      x ∈ Ioo (0 : ℝ) (1/4) ∧ HasDerivAt f (deriv f x) x ∧ -deriv f x ∈ Icc 0 (1/2) := by
  have hi : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (1/4)), x ∈ Ioo (0 : ℝ) (1/4) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,hl.ae_differentiableWithinAt_real measurableSet_Icc] with x hx dx
  have hn := Icc_mem_nhds hx.1 hx.2
  have hu : deriv f x ≤ 0 := by
    rw [← derivWithin_of_mem_nhds hn]
    exact hm.derivWithin_nonpos
  have hd := norm_deriv_le_of_lipschitzOn hn hl
  norm_num [Real.norm_eq_abs] at hd
  exact ⟨hx,(dx.differentiableAt hn).hasDerivAt,neg_nonneg.mpr hu,
    (neg_le_abs _).trans hd⟩

variable (hf : ConvexOn ℝ (Icc 0 (1/4)) f)
    (hm : AntitoneOn f (Icc 0 (1/4))) (hl : LipschitzOnWith (1/2) f (Icc 0 (1/4)))
    (h₀ : f 0 = a) (he : f (1/4) = 0) (chart : TentChart f a)
include hf hm hl h₀ he chart

theorem exists_slope {P : ℝ → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (1/4)), P x) :
    ∃ x ∈ Ioo (0 : ℝ) (1/4), P x ∧ HasDerivAt f (deriv f x) x ∧
      0 < -deriv f x ∧ -deriv f x < 1/2 := by
  by_contra hn
  have hd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (1/4)),
      HasDerivAt f 0 x ∨ HasDerivAt f (-1/2) x := by
    filter_upwards [hp,ae_slope hm hl] with x hx dx
    obtain ⟨hi,hd,lo,up⟩ := dx
    rcases lo.eq_or_lt with e|l
    · left
      rwa [show deriv f x = 0 by linarith] at hd
    rcases up.eq_or_lt with e|u
    · right
      rwa [show deriv f x = -1/2 by linarith] at hd
    exact (hn ⟨x,hi,hx,hd,l,u⟩).elim
  obtain ⟨h,hb,hp,ha⟩ := chart (TentExclusion.tent hf hm hl h₀ he hd)
  exact TentExclusion.exclude hb hp ha

theorem positive :
    0 < volume {x ∈ Icc (0 : ℝ) (1/4) | 0 < -deriv f x ∧ -deriv f x < 1/2} := by
  apply pos_of_ne_zero
  intro hz
  have hp : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (1/4)),
      ¬ (0 < -deriv f x ∧ -deriv f x < 1/2) := by
    rw [ae_restrict_iff' measurableSet_Icc,ae_iff]
    simpa only [not_imp,not_not] using hz
  obtain ⟨_,_,hn,_,l,u⟩ := exists_slope hf hm hl h₀ he chart hp
  exact hn ⟨l,u⟩

end
end IceEntropy.TentProfile
