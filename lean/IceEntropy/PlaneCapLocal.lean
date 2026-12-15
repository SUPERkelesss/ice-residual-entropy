module

public import IceEntropy.PlaneCap
public import IceEntropy.PlaneDirichlet
import Mathlib.Tactic.Linarith

public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral AngularDomination

variable {a b l r k c L₀ R₀ : ℝ} {U L : P → ℝ}

theorem cap_local (m : Material a b L)
    (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
    (h : Lip a b U) (hl : l < r) (hk : |k| ≤ a)
    (side : ∀ z, U (l,z) ≤ affine (k,0) c (l,z) ∧ U (r,z) ≤ affine (k,0) c (r,z))
    (h₁ : L₀ ≤ l) (h₂ : r ≤ R₀)
    (i : FiniteCost L (Ico L₀ R₀ ×ˢ univ) U) :
    ∃ V, Lip a b V ∧ FiniteCost L (Ico L₀ R₀ ×ˢ univ) V ∧
      energy L (Ico L₀ R₀ ×ˢ univ) V ≤ energy L (Ico L₀ R₀ ×ˢ univ) U ∧
      (∀ x ∈ Icc l r, ∀ z, V (x,z) ≤ affine (k,0) c (x,z)) ∧
      (∀ x ∉ Ioo l r, ∀ z, V (x,z) = U (x,z)) := by
  let D : Set P := Ico l r ×ˢ univ
  let Ω : Set P := Ico L₀ R₀ ×ˢ univ
  let W := U ⊓ affine (k,0) c
  let V := glue D U W
  have md : MeasurableSet D := measurableSet_Ico.prod MeasurableSet.univ
  have mo : MeasurableSet Ω := measurableSet_Ico.prod MeasurableSet.univ
  have sub : D ⊆ Ω := prod_mono (Ico_subset_Ico h₁ h₂) Subset.rfl
  have w : Lip a b W := h.min (affine_lip (q := (k,0)) ⟨hk,by simpa using m.z.le⟩ c)
  have left (z : ℝ) : W (l,z) = U (l,z) := min_eq_left (side z).1
  have eq : EqOn U W (frontier D) := by
    rw [show D = Ico l r ×ˢ univ from rfl,frontier_prod_eq,frontier_Ico hl,frontier_univ,
      prod_empty,empty_union]
    rintro ⟨x,z⟩ ⟨hx,_⟩
    change x = l ∨ x = r at hx
    rcases hx with rfl | rfl
    · exact (left z).symm
    · exact (min_eq_left (side z).2).symm
  have v : Lip a b V := h.glue w eq
  have inside : EqOn W V D := fun _ hp => (glue_of_mem hp).symm
  have outside : EqOn U V (Ω \ D) := fun _ hp => (glue_of_notMem hp.2).symm
  obtain ⟨iw,ew⟩ := cap_energy m even h hl hk side (IntegrableOn.mono_set i sub)
  have e₁ := equal_cost w v md inside L
  have e₂ := equal_cost h v (mo.diff md) outside L
  have iv : FiniteCost L Ω V := by
    have j : IntegrableOn (cost L V) D μ := Integrable.congr iw e₁
    have j' : IntegrableOn (cost L V) (Ω \ D) μ :=
      Integrable.congr (IntegrableOn.mono_set i sdiff_subset) e₂
    exact (j.union j').mono_set fun p hp => by
      by_cases hd : p ∈ D
      · exact .inl hd
      · exact .inr ⟨hp,hd⟩
  refine ⟨V,v,iv,?_,?_,?_⟩
  · have ed := integral_congr_ae e₂
    rw [setIntegral_sdiff md i sub,setIntegral_sdiff md iv sub] at ed
    change energy L D W ≤ energy L D U at ew
    change energy L Ω V ≤ energy L Ω U
    unfold energy at ew ⊢
    rw [integral_congr_ae e₁] at ew
    linarith only [ed,ew]
  · intro x hx z
    rcases hx.2.eq_or_lt with rfl | hr
    · have hn : (x,z) ∉ D := fun hp => lt_irrefl _ hp.1.2
      exact (glue_of_notMem hn).trans_le (side z).2
    · have hd : (x,z) ∈ D := ⟨⟨hx.1,hr⟩,mem_univ _⟩
      exact (inside hd).symm.trans_le (min_le_right _ _)
  · intro x hx z
    by_cases hd : (x,z) ∈ D
    · have he : x = l := (hd.1.1.eq_or_lt.resolve_right fun h' => hx ⟨h',hd.1.2⟩).symm
      subst x
      exact (inside hd).symm.trans (left z)
    · exact glue_of_notMem hd

end IceEntropy.PlaneClass
