module

public import IceEntropy.PlaneClass
import all IceEntropy.PlaneGradient
import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
namespace IceEntropy.PlaneClass
open Set MeasureTheory LogGeometry SlabIntegral PlaneGradient AngularDomination
noncomputable section

def zflip (t : ℝ) (U : P → ℝ) (p : P) := U (p.1,t-p.2)

variable {a b : ℝ} {L U : P → ℝ}

theorem Lip.zflip (h : Lip a b U) (t : ℝ) : Lip a b (zflip t U) := by
  refine ⟨fun x y z => h.x x y (t-z), ?_⟩
  intro x z s
  have e := h.z x (t-z) (t-s)
  rw [show t-z-(t-s) = s-z by ring, abs_sub_comm s z] at e
  exact e

@[simp] theorem zflip_zflip (t : ℝ) (U : P → ℝ) : zflip t (zflip t U) = U := by
  funext p
  simp [zflip]

theorem slope_zflip (t : ℝ) (U : P → ℝ) (p : P) :
    slope (zflip t U) p = ((slope U (p.1,t-p.2)).1, -(slope U (p.1,t-p.2)).2) := by
  unfold PlaneGradient.slope zflip
  dsimp only
  rw [deriv_comp_const_sub (fun z => U (p.1,z)) t p.2]

private def reflZ (t : ℝ) : P ≃ᵐ P where
  toFun p := (p.1,t-p.2)
  invFun p := (p.1,t-p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_const.sub measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_const.sub measurable_snd)

private theorem preserve (t : ℝ) : MeasurePreserving (reflZ t) μ μ :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (volume.measurePreserving_sub_left t)

variable (mat : Material a b L) (lip : Lip a b U)
  (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
include mat lip even

theorem cost_zflip (t : ℝ) (p : P) :
    cost L (zflip t U) p = cost L U (p.1,t-p.2) := by
  simp only [cost, Function.comp_apply, slope_zflip]
  exact even _ (lip.mem mat.x.le mat.z.le _)

private theorem comp_flip (t : ℝ) : cost L (zflip t U) ∘ reflZ t = cost L U := by
  funext p
  change cost L (zflip t U) (p.1,t-p.2) = _
  rw [cost_zflip mat lip even]
  simp

theorem finite_zflip (t : ℝ) (X D : Set ℝ) :
    FiniteCost L (X ×ˢ D) (zflip t U) ↔
      FiniteCost L (X ×ˢ ((fun z => t-z) ⁻¹' D)) U := by
  unfold FiniteCost
  rw [← (preserve t).integrableOn_comp_preimage (reflZ t).measurableEmbedding,
    comp_flip mat lip even]
  rfl

theorem energy_zflip (t : ℝ) (X D : Set ℝ) :
    energy L (X ×ˢ D) (zflip t U) =
      energy L (X ×ˢ ((fun z => t-z) ⁻¹' D)) U := by
  unfold energy
  rw [← (preserve t).setIntegral_preimage_emb (reflZ t).measurableEmbedding]
  change (∫ p in (reflZ t) ⁻¹' (X ×ˢ D), (cost L (zflip t U) ∘ reflZ t) p ∂μ) = _
  rw [comp_flip mat lip even]
  rfl

end
end IceEntropy.PlaneClass
