module

public import IceEntropy.PlaneZFlip
public import IceEntropy.PlanePaste

@[expose] public section
namespace IceEntropy.PlaneClass
open Set MeasureTheory LogGeometry SlabIntegral AngularDomination
noncomputable section

def polar (t : ℝ) (U : P → ℝ) (p : P) :=
  if p.2 ≤ t then max (U p) (zflip (2*t) U p) else min (U p) (zflip (2*t) U p)

variable {a b : ℝ} {L U : P → ℝ}

theorem Lip.polar (h : Lip a b U) (t : ℝ) : Lip a b (polar t U) := by
  let D := {p : P | p.2 ≤ t}
  have e : PlaneClass.polar t U = PlaneClass.glue D (U ⊓ PlaneClass.zflip (2*t) U)
      (U ⊔ PlaneClass.zflip (2*t) U) := by
    funext p
    by_cases hp : p ∈ D
    · rw [glue_of_mem hp, PlaneClass.polar, ite_eq_left (show p.2 ≤ t from hp)]
      rfl
    · rw [glue_of_notMem hp, PlaneClass.polar, ite_eq_right (show ¬p.2 ≤ t from hp)]
      rfl
  rw [e]
  apply (h.min (h.zflip _)).glue (h.max (h.zflip _))
  intro p hp
  rw [frontier_eq_closure_inter_closure] at hp
  have hl : p.2 ≤ t := (isClosed_le continuous_snd continuous_const).closure_subset_iff.mpr
    (Subset.rfl : D ⊆ D) hp.1
  have hr : t ≤ p.2 := closure_minimal (s := Dᶜ) (t := {x : P | t ≤ x.2})
    (fun q hq => (lt_of_not_ge (show ¬q.2 ≤ t from hq)).le) (isClosed_le continuous_const continuous_snd) hp.2
  have he : PlaneClass.zflip (2*t) U p = U p := by
    unfold PlaneClass.zflip
    rw [show 2*t-p.2 = p.2 by linarith]
  simp [he]

private theorem pair (t : ℝ) (U : P → ℝ) (p : P) :
    (polar t U p = U p ∧ zflip (2*t) (polar t U) p = zflip (2*t) U p) ∨
    (polar t U p = zflip (2*t) U p ∧ zflip (2*t) (polar t U) p = U p) := by
  simp only [polar, zflip, sub_sub_cancel, Prod.mk.eta]
  rcases lt_trichotomy p.2 t with hp | hp | hp
  · rw [ite_eq_left hp.le, ite_eq_right (by linarith : ¬ 2*t-p.2 ≤ t)]
    rcases le_total (U p) (U (p.1,2*t-p.2)) with e|e
    · exact Or.inr ⟨max_eq_right e,min_eq_right e⟩
    · exact Or.inl ⟨max_eq_left e,min_eq_left e⟩
  · rw [show 2*t-p.2 = p.2 by linarith]
    simp
  · rw [ite_eq_right hp.not_ge, ite_eq_left (by linarith : 2*t-p.2 ≤ t)]
    rcases le_total (U p) (U (p.1,2*t-p.2)) with e|e
    · exact Or.inl ⟨min_eq_left e,max_eq_left e⟩
    · exact Or.inr ⟨min_eq_right e,max_eq_right e⟩

theorem polar_energy (m : Material a b L) (h : Lip a b U)
    (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p) (t : ℝ) (X : Set ℝ)
    (i : FiniteCost L (X ×ˢ univ) U) :
    FiniteCost L (X ×ˢ univ) (polar t U) ∧
      energy L (X ×ˢ univ) (polar t U) = energy L (X ×ˢ univ) U := by
  have hp := h.polar t
  have hz := h.zflip (2*t)
  have hq := hp.zflip (2*t)
  have eq : ∀ᵐ p ∂μ.restrict (X ×ˢ univ),
      cost L (polar t U) p + cost L (zflip (2*t) (polar t U)) p =
      cost L U p + cost L (zflip (2*t) U) p := by
    apply ae_restrict_of_ae
    filter_upwards [cost_eq_contact L hp h, cost_eq_contact L hq hz,
      cost_eq_contact L hp hz, cost_eq_contact L hq h] with p h₁ h₂ h₃ h₄
    rcases pair t U p with ⟨e,g⟩ | ⟨e,g⟩
    · rw [h₁ e,h₂ g]
    · rw [h₃ e,h₄ g,add_comm]
  have iz := (finite_zflip m h even (2*t) X univ).mpr i
  have ip : FiniteCost L (X ×ˢ univ) (polar t U) := by
    unfold FiniteCost IntegrableOn at i iz ⊢
    apply (i.add iz).mono' (measurable_cost m hp).aestronglyMeasurable
    filter_upwards [eq] with p he
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative m hp p),Pi.add_apply,← he]
    exact le_add_of_nonneg_right (nonnegative m hq p)
  have iq := (finite_zflip m hp even (2*t) X univ).mpr ip
  refine ⟨ip,?_⟩
  have e : energy L (X ×ˢ univ) (polar t U) + energy L (X ×ˢ univ) (zflip (2*t) (polar t U)) =
      energy L (X ×ˢ univ) U + energy L (X ×ˢ univ) (zflip (2*t) U) := by
    unfold energy
    rw [← integral_add ip iq, ← integral_add i iz]
    exact integral_congr_ae eq
  rw [energy_zflip m hp even, energy_zflip m h even, preimage_univ] at e
  linarith

end
end IceEntropy.PlaneClass
