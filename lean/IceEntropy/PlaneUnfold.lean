module

public import IceEntropy.PlaneZFlip
public import IceEntropy.PlaneCylinder

@[expose] public section
namespace IceEntropy.PlaneClass
open Set MeasureTheory LogGeometry SlabIntegral AngularDomination
noncomputable section

def unfoldZ (U : P → ℝ) (p : P) := U (p.1,|p.2|)

variable {a b : ℝ} {L U : P → ℝ}

theorem Lip.unfoldZ (h : Lip a b U) (hb : 0 ≤ b) : Lip a b (unfoldZ U) :=
  ⟨fun _ _ _ => h.x _ _ _, fun x z t => (h.z x |z| |t|).trans
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub z t) hb)⟩

private theorem split_measure (X : Set ℝ) :
    μ.restrict (X ×ˢ univ) = μ.restrict (X ×ˢ Ioi 0) + μ.restrict (X ×ˢ Iio 0) := by
  have e : (volume : Measure ℝ).restrict (Ioi 0) + volume.restrict (Iio 0) = volume := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic, ← compl_Ioi, Measure.restrict_add_restrict_compl
      measurableSet_Ioi]
  unfold μ
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.prod_add, e, Measure.restrict_univ]

private theorem upper (L U : P → ℝ) (X : Set ℝ) :
    cost L (unfoldZ U) =ᵐ[μ.restrict (X ×ˢ Ioi 0)] cost L U := by
  have mem : ∀ᵐ p ∂μ.restrict (X ×ˢ Ioi 0), 0 < p.2 := by
    have sub : X ×ˢ Ioi (0:ℝ) ⊆ Prod.snd ⁻¹' Ioi (0:ℝ) := fun _ hp => hp.2
    exact ae_mono (Measure.restrict_mono sub le_rfl)
      (ae_restrict_mem (measurableSet_Ioi.preimage measurable_snd))
  filter_upwards [mem] with p hp
  apply congrArg L
  apply slope_eq_of_nhds
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  exact congrArg U (Prod.ext rfl (abs_of_pos hx))

private theorem flip_eq (U : P → ℝ) : zflip 0 (unfoldZ U) = unfoldZ U := by
  funext p
  simp [zflip, unfoldZ]

private theorem pre : (fun z : ℝ => 0-z) ⁻¹' Ioi 0 = Iio 0 := by
  ext z
  simp

variable (m : Material a b L) (h : Lip a b U)
  (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
include m h even

theorem finite_unfoldZ (X : Set ℝ) :
    FiniteCost L (X ×ˢ univ) (unfoldZ U) ↔ FiniteCost L (X ×ˢ Ioi 0) U := by
  have e := finite_zflip m (h.unfoldZ m.z.le) even 0 X (Ioi 0)
  rw [flip_eq, pre] at e
  unfold FiniteCost IntegrableOn at e ⊢
  rw [split_measure, integrable_add_measure, ← e, and_self]
  exact integrable_congr (upper L U X)

theorem energy_unfoldZ (X : Set ℝ) (i : FiniteCost L (X ×ˢ Ioi 0) U) :
    energy L (X ×ˢ univ) (unfoldZ U) = 2 * energy L (X ×ˢ Ioi 0) U := by
  have e := energy_zflip m (h.unfoldZ m.z.le) even 0 X (Ioi 0)
  rw [flip_eq, pre] at e
  have hi := (finite_unfoldZ m h even X).mpr i
  unfold FiniteCost IntegrableOn at hi
  rw [split_measure, integrable_add_measure] at hi
  unfold energy at e ⊢
  rw [split_measure, integral_add_measure hi.1 hi.2, ← e, integral_congr_ae (upper L U X),
    two_mul]

end
end IceEntropy.PlaneClass
