module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Surface action §4. Raising a potential decreases its response on the contact set. -/

@[expose] public section
namespace IceEntropy.SurfaceDerivative
open Set Filter Topology MeasureTheory
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : (X → ℝ) → ℝ} {f g bf bg : X → ℝ}

def Submodular (V : (X → ℝ) → ℝ) : Prop :=
  ∀ f g, V (f ⊓ g) + V (f ⊔ g) ≤ V f + V g

def raiseOn (f : X → ℝ) (A : Set X) (t : ℝ) : X → ℝ :=
  fun x => f x + A.indicator (fun _ => t) x

def Response (μ : Measure X) (V : (X → ℝ) → ℝ) (f b : X → ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    HasDerivWithinAt (fun t => V (raiseOn f A t)) (∫ x in A, b x ∂μ) (Ici 0) 0

/-- Only compare the upper potential with a positive increment of
the lower potential on a measurable part of the contact set. -/
def ContactSubmodular (V : (X → ℝ) → ℝ) (f g : X → ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → (∀ x ∈ A, f x = g x) →
    ∀ t : ℝ, 0 < t →
      V (f ⊓ raiseOn g A t) + V (f ⊔ raiseOn g A t) ≤ V f + V (raiseOn g A t)

theorem Submodular.contact (hV : Submodular V) (f g : X → ℝ) :
    ContactSubmodular V f g := fun A _ _ t _ => hV f (raiseOn g A t)

theorem contact_integral (hV : ContactSubmodular V f g) (hfg : g ≤ f)
    (hf : Response μ V f bf) (hg : Response μ V g bg)
    {A : Set X} (hA : MeasurableSet A) (he : ∀ x ∈ A, f x = g x) :
    (∫ x in A, bf x ∂μ) ≤ ∫ x in A, bg x ∂μ := by
  have slope_limit (u b : X → ℝ) (hu : Response μ V u b) :
      Tendsto (slope (fun t => V (raiseOn u A t)) 0) (𝓝[>] 0) (𝓝 (∫ x in A, b x ∂μ)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
      ((hu A hA).mono Ioi_subset_Ici_self)
  refine le_of_tendsto_of_tendsto (slope_limit _ _ hf) (slope_limit _ _ hg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hi : f ⊓ raiseOn g A t = g := by
    funext x
    by_cases hx : x ∈ A
    · simp [raiseOn, hx, he x hx, ht.le]
    · simp [raiseOn, hx, min_eq_right (hfg x)]
  have hs : f ⊔ raiseOn g A t = raiseOn f A t := by
    funext x
    by_cases hx : x ∈ A
    · simp [raiseOn, hx, he x hx, ht.le]
    · simp [raiseOn, hx, max_eq_left (hfg x)]
  have h := hV A hA he t ht
  rw [hi, hs] at h
  have hz (u : X → ℝ) : raiseOn u A 0 = u := by funext x; simp [raiseOn]
  simp only [slope_def_field, hz, sub_zero]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem contact_ae (hV : ContactSubmodular V f g) (hfg : g ≤ f)
    (hf : Response μ V f bf) (hg : Response μ V g bg)
    (hc : MeasurableSet {x | f x = g x})
    (mf : Measurable bf) (mg : Measurable bg)
    (ifb : Integrable bf μ) (igb : Integrable bg μ) :
    ∀ᵐ x ∂μ, f x = g x → bf x ≤ bg x := by
  let A := {x | f x = g x} ∩ {x | bg x < bf x}
  have hA : MeasurableSet A := hc.inter (measurableSet_lt mg mf)
  have h := contact_integral hV hfg hf hg hA (fun _ hx => hx.1)
  have hl : bg ≤ᵐ[μ.restrict A] bf :=
    (ae_restrict_mem hA).mono fun _ hx => le_of_lt hx.2
  have he := (integral_eq_iff_of_ae_le igb.integrableOn ifb.integrableOn hl).mp
    (le_antisymm (integral_mono_ae igb.integrableOn ifb.integrableOn hl) h)
  filter_upwards [(ae_restrict_iff' hA).mp he] with x hx
  intro heq
  by_contra! hlt
  exact hlt.ne (hx ⟨heq,hlt⟩)

end
end IceEntropy.SurfaceDerivative
