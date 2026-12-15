module

public import IceEntropy.SurfaceDerivative
public import IceEntropy.SurfaceOrder

/-! Surface action §4, (7), for bounded measurable potentials. Only
the two inputs and their minimum need to have response data. -/

@[expose] public section
namespace IceEntropy.SurfaceContraction
open MeasureTheory Set SurfaceDerivative Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : (X → ℝ) → ℝ} {f g b c u : X → ℝ}

structure Potential (f : X → ℝ) : Prop where
  meas : Measurable f
  bounded : ∃ M : ℝ, ∀ x, |f x| ≤ M

theorem Potential.inf (hf : Potential f) (hg : Potential g) : Potential (f ⊓ g) := by
  obtain ⟨M,hM⟩ := hf.bounded
  obtain ⟨N,hN⟩ := hg.bounded
  refine ⟨hf.meas.min hg.meas, max M N, fun x => ?_⟩
  rcases le_total (f x) (g x) with h|h
  · simpa only [Pi.inf_apply,min_eq_left h] using (hM x).trans (le_max_left M N)
  · simpa only [Pi.inf_apply,min_eq_right h] using (hN x).trans (le_max_right M N)

theorem Potential.raise (hf : Potential f) {A : Set X} (ha : MeasurableSet A) (t : ℝ) :
    Potential (raiseOn f A t) := by
  obtain ⟨M,hM⟩ := hf.bounded
  refine ⟨hf.meas.add (measurable_const.indicator ha), M + |t|, fun x => ?_⟩
  apply (abs_add_le _ _).trans
  refine add_le_add (hM x) ?_
  by_cases hx : x ∈ A <;> simp [hx]

def BoundedSubmodular (V : (X → ℝ) → ℝ) : Prop :=
  ∀ f g, Potential f → Potential g → V (f ⊓ g) + V (f ⊔ g) ≤ V f + V g

theorem BoundedSubmodular.contact (hV : BoundedSubmodular V)
    (hf : Potential f) (hg : Potential g) : ContactSubmodular V f g :=
  fun _ ha _ t _ => hV _ _ hf (hg.raise ha t)

structure Data (μ : Measure X) (V : (X → ℝ) → ℝ) (f b : X → ℝ) : Prop where
  deriv : Response μ V f b
  meas : Measurable b
  bound : ∀ᵐ x ∂μ, |b x| ≤ 1/2

variable [IsFiniteMeasure μ]

theorem Data.integrable (hb : Data μ V f b) : Integrable b μ :=
  Integrable.of_bound hb.meas.aestronglyMeasurable (1/2) hb.bound

theorem contraction (hV : BoundedSubmodular V) (hf : Potential f) (hg : Potential g)
    (hb : Data μ V f b) (hc : Data μ V g c) (hu : Data μ V (f ⊓ g) u)
    (eb : (∫ x, b x ∂μ) = ∫ x, u x ∂μ) (ec : (∫ x, c x ∂μ) = ∫ x, u x ∂μ) :
    (∫ x, |b x - c x| ∂μ) ≤ 2 * μ.real {x | f x ≠ g x} := by
  have hm := hf.inf hg
  have h₁ := contact_ae (hV.contact hf hm) inf_le_left hb.deriv hu.deriv
    (measurableSet_eq_fun hf.meas hm.meas) hb.meas hu.meas hb.integrable hu.integrable
  have h₂ := contact_ae (hV.contact hg hm) inf_le_right hc.deriv hu.deriv
    (measurableSet_eq_fun hg.meas hm.meas) hc.meas hu.meas hc.integrable hu.integrable
  refine SurfaceOrder.potential_bound hf.meas hg.meas hb.integrable hc.integrable hu.integrable
    eb ec hb.bound hc.bound hu.bound ?_ ?_
  · exact h₁.mono fun _ h he => h (min_eq_left he).symm
  · exact h₂.mono fun _ h he => h (min_eq_right he).symm

/-- Constant shifts of bounded measurable potentials preserve the action. -/
def ShiftInvariant (V : (X → ℝ) → ℝ) : Prop :=
  ∀ f, Potential f → ∀ t : ℝ, V (fun x => f x + t) = V f

omit [IsFiniteMeasure μ] in
theorem total_zero (hi : ShiftInvariant V) (hf : Potential f) (hb : Response μ V f b) :
    (∫ x, b x ∂μ) = 0 := by
  have hd := hb univ MeasurableSet.univ
  have he : (fun t => V (raiseOn f univ t)) = (fun _ : ℝ => V f) := by
    funext t
    rw [show raiseOn f univ t = (fun x => f x + t) by funext x; simp [raiseOn]]
    exact hi f hf t
  rw [he, setIntegral_univ] at hd
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
    (hd.mono Ioi_subset_Ici_self)
  refine tendsto_nhds_unique_of_forall ht tendsto_const_nhds ?_
  intro t
  simp [slope_def_field]

theorem of_shift (hV : BoundedSubmodular V) (hi : ShiftInvariant V)
    (hf : Potential f) (hg : Potential g) (hb : Data μ V f b)
    (hc : Data μ V g c) (hu : Data μ V (f ⊓ g) u) :
    (∫ x, |b x - c x| ∂μ) ≤ 2 * μ.real {x | f x ≠ g x} := by
  have hz := total_zero hi (hf.inf hg) hu.deriv
  exact contraction hV hf hg hb hc hu ((total_zero hi hf hb.deriv).trans hz.symm)
    ((total_zero hi hg hc.deriv).trans hz.symm)

end IceEntropy.SurfaceContraction
