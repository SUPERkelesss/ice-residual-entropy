module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Surface action §4, (7). The order of the responses off the
change set is an input. Equal total integrals suffice for cancellation. -/

@[expose] public section
namespace IceEntropy.SurfaceOrder
open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {b c u : X → ℝ} {A B : Set X}

/-- The exceptional set may be arbitrary, with its outer measure on
the right. The linear part of the pointwise estimate integrates to zero. -/
theorem ordered (hb : Integrable b μ) (hc : Integrable c μ)
    (he : (∫ x, b x ∂μ) = ∫ x, c x ∂μ)
    (bb : ∀ᵐ x ∂μ, |b x| ≤ 1/2) (bc : ∀ᵐ x ∂μ, |c x| ≤ 1/2)
    (ho : ∀ᵐ x ∂μ, x ∉ A → b x ≤ c x) :
    (∫ x, |b x - c x| ∂μ) ≤ 2 * μ.real A := by
  have hm := measurableSet_toMeasurable μ A
  have hi := (integrable_const (μ := μ) (2:ℝ)).indicator hm
  have hd : Integrable (fun x => c x - b x) μ := hc.sub hb
  have h : (∫ x, |b x - c x| ∂μ) ≤
      ∫ x, (c x - b x) + (toMeasurable μ A).indicator (fun _ => (2:ℝ)) x ∂μ := by
    apply integral_mono_ae (hb.sub hc).abs (hd.add hi)
    filter_upwards [bb,bc,ho] with x hx hy hz
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases hx' : x ∈ toMeasurable μ A
    · rw [indicator_of_mem hx']
      exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]⟩
    · have hxc := hz (fun ha => hx' (subset_toMeasurable μ A ha))
      rw [indicator_of_notMem hx',abs_of_nonpos (sub_nonpos.mpr hxc)]
      linarith
  rw [integral_add hd hi, integral_sub hc hb, he, sub_self, zero_add,
    integral_indicator_const _ hm, smul_eq_mul,Measure.real,measure_toMeasurable,mul_comm] at h
  exact h

/-- Compare both responses to the same reference response. -/
theorem two_sets (hb : Integrable b μ) (hc : Integrable c μ) (hu : Integrable u μ)
    (heb : (∫ x, b x ∂μ) = ∫ x, u x ∂μ) (hec : (∫ x, c x ∂μ) = ∫ x, u x ∂μ)
    (bb : ∀ᵐ x ∂μ, |b x| ≤ 1/2) (bc : ∀ᵐ x ∂μ, |c x| ≤ 1/2)
    (bu : ∀ᵐ x ∂μ, |u x| ≤ 1/2) (ha : MeasurableSet A) (hd : Disjoint A B)
    (oa : ∀ᵐ x ∂μ, x ∉ A → b x ≤ u x) (ob : ∀ᵐ x ∂μ, x ∉ B → c x ≤ u x) :
    (∫ x, |b x - c x| ∂μ) ≤ 2 * μ.real (A ∪ B) := by
  have h₁ : Integrable (fun x => |b x - u x|) μ := (hb.sub hu).abs
  have h₂ : Integrable (fun x => |c x - u x|) μ := (hc.sub hu).abs
  calc
    _ ≤ ∫ x, |b x - u x| + |c x - u x| ∂μ := by
      apply integral_mono_ae (hb.sub hc).abs (h₁.add h₂)
      exact Eventually.of_forall fun x => by
        simp only [Pi.add_apply,Pi.sub_apply]
        rw [abs_sub_comm (c x) (u x)]
        exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [integral_add h₁ h₂, union_comm, measureReal_union hd.symm ha,
        add_comm (μ.real B),mul_add]
      exact add_le_add (ordered hb hu heb bb bu oa) (ordered hc hu hec bc bu ob)

/-- For potentials f and g the reference u represents the response
at their pointwise minimum. -/
theorem potential_bound {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hb : Integrable b μ) (hc : Integrable c μ) (hu : Integrable u μ)
    (heb : (∫ x, b x ∂μ) = ∫ x, u x ∂μ) (hec : (∫ x, c x ∂μ) = ∫ x, u x ∂μ)
    (bb : ∀ᵐ x ∂μ, |b x| ≤ 1/2) (bc : ∀ᵐ x ∂μ, |c x| ≤ 1/2)
    (bu : ∀ᵐ x ∂μ, |u x| ≤ 1/2)
    (ofg : ∀ᵐ x ∂μ, f x ≤ g x → b x ≤ u x)
    (ogf : ∀ᵐ x ∂μ, g x ≤ f x → c x ≤ u x) :
    (∫ x, |b x - c x| ∂μ) ≤ 2 * μ.real {x | f x ≠ g x} := by
  have e : {x | f x ≠ g x} = {x | g x < f x} ∪ {x | f x < g x} := by
    ext x
    exact ne_iff_lt_or_gt.trans or_comm
  rw [e]
  refine two_sets hb hc hu heb hec bb bc bu (measurableSet_lt hg hf)
    (Set.disjoint_left.mpr fun x h₁ h₂ => (show g x < f x from h₁).not_gt h₂) ?_ ?_
  · exact ofg.mono fun _ h hn => h (le_of_not_gt hn)
  · exact ogf.mono fun _ h hn => h (le_of_not_gt hn)

end IceEntropy.SurfaceOrder
