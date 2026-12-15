module

public import IceEntropy.HeightAverage
public import IceEntropy.RectangleSplit
import all IceEntropy.SquareCost
import all IceEntropy.CornerDrop

/-!
From the modified corner to the sign of an actual slab integral.
Endpoint intervals use only the secants of the bottom trace. No limit
of a nonlinear function of a weakly convergent gradient is taken.
-/

@[expose] public section
namespace IceEntropy.PlanarResponse
open MeasureTheory Filter Topology Set RectangleAverage HeightAverage
open CornerScaling ResponseLaw SquareCost FacetChoice EndpointAverage
open CornerBarrier InsertedPlane SawtoothOrder
noncomputable section

structure Density (C : Cost) (R : ℝ → ℝ → ℝ) : Prop where
  continuous : CostContinuous C
  optimal : Optimizes C R
  formula : ∃ s : ℝ, FacetFormula C s
  mix : Averaging C
  symm : ∀ a b c : ℝ, Feasible a b c (1/2) →
    C (1-a) (1-c) (1-b) (1/2) = C a b c (1/2)

def resp (R : ℝ → ℝ → ℝ) (b j : Field2) (p : ℝ × ℝ) := R (b p) (j p)

def integral (B : ℝ) (R : ℝ → ℝ → ℝ) (b j : Field2) (t : ℝ) :=
  ∫ p in box (-2*B) (1-2*B) t, resp R b j p ∂μ

variable {C : Cost} {R : ℝ → ℝ → ℝ} {U H : Height} {b j : Field2} {B τ l r : ℝ}

theorem endpoint (hc : Density C R) (hu : Primitive U b j) (hl : l < r)
    (hn : U r 0 - U l 0 = 0 ∨ U r 0 - U l 0 = (r-l)/2) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), -ε ≤ avg l r t (resp R b j) := by
  obtain ⟨s,hf⟩ := hc.formula
  have he := endpoints hc.continuous hc.optimal hf hc.mix hc.symm
  refine eventually_lower (b := fun _ : ℝ => b) (j := fun _ => j)
    (B := fun t => avg l r t b) he (Eventually.of_forall fun _ => hu.range) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (response hl ht (hu.fields l r t) hc.continuous hc.optimal).1
  · have h := first_limit hu hl
    rcases hn with hz|hh
    · left
      simpa only [hz,zero_div] using h
    · right
      rw [hh,show (r-l)/2/(r-l) = 1/2 by field_simp] at h
      exact h

theorem middle (hc : Density C R) (hu : Primitive U b j) (hl : l < r)
    (hn : U r 0 - U l 0 = (r-l)/4) (hτ : 0 < τ)
    (hd : ∀ x ∈ Icc l r, ∀ t, 0 < t → t ≤ τ → 11/12 ≤ (U x 0 - U x t)/t) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), 1/12-ε ≤ avg l r t (resp R b j) := by
  intro ε hε
  have h := first_limit hu hl
  rw [hn,show (r-l)/4/(r-l) = 1/4 by field_simp] at h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hτ),
      h.eventually_const_lt (show 1/4-ε < 1/4 by linarith)] with t ht hle hb
  have hj := second_lower hu hl ht (11/12) (fun x hx => hd x hx t ht (le_of_lt hle))
  have hm := (response hl ht (hu.fields l r t) hc.continuous hc.optimal).2
  unfold resp
  linarith

/-- Here the four trace values are enough. -/
theorem lower (hc : Density C R) (hu : Primitive U b j)
    (hp : 0 < τ) (hs : 4*τ < min B (1/2-B))
    (hl : U (-2*B) 0 = -B) (hl' : U (-τ/4) 0 = -τ/8)
    (hr' : U (τ/4) 0 = 0) (hr : U (1-2*B) 0 = 0)
    (hd : ∀ x, |x| ≤ τ/4 → ∀ t, 0 < t → t ≤ τ → 11/12 ≤ (U x 0 - U x t)/t) :
    ∀ c < τ/24, ∀ᶠ t in 𝓝[>] (0:ℝ), c < integral B R b j t / t := by
  intro c hlt
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  have l₁ : -2*B < -τ/4 := by linarith
  have l₂ : -τ/4 < τ/4 := by linarith
  have l₃ : τ/4 < 1-2*B := by linarith
  let e := (τ/24-c)/2
  have he : 0 < e := by unfold e; linarith
  have h₁ := endpoint hc hu l₁ (Or.inr (by rw [hl,hl'];ring)) e he
  have h₂ := middle hc hu l₂ (by rw [hl',hr'];ring) hp
    (fun x hx => hd x (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)) e he
  have h₃ := endpoint hc hu l₃ (Or.inl (by rw [hr',hr];ring)) e he
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with t ht a₁ a₂ a₃
  have hi : IntegrableOn (resp R b j) (box (-2*B) (1-2*B) t) μ :=
    ((hu.fields _ _ t).integrable hc.continuous hc.optimal).2.2
  unfold integral
  rw [RectangleSplit.split_three l₁ l₂ l₃ ht hi]
  have k₁ := mul_le_mul_of_nonneg_left a₁ (sub_nonneg.mpr l₁.le)
  have k₂ := mul_le_mul_of_nonneg_left a₂ (sub_nonneg.mpr l₂.le)
  have k₃ := mul_le_mul_of_nonneg_left a₃ (sub_nonneg.mpr l₃.le)
  have ec : c < τ/24-e := by unfold e; linarith
  linarith only [k₁,k₂,k₃,ec]

def trace (B τ : ℝ) (U : Height) : Prop :=
  ∀ x ∈ Icc (-2*B) (1-2*B),
    U x 0 = min (min (x/2) 0) (CornerDrop.plane τ x 0)

theorem sign (hc : Density C R) (hB : 0 < B) (hC : B < 1/2)
    (ht : ∀ x, H x 0 = bottom B x) (hs : Horizontal H) (hd : Comparison H)
    (hv : ∀ x t, 0 ≤ t → H x 0 - t ≤ H x t) (hmid : Midpoints H B)
    (ha : Charts (profile H)) :
    ∃ τ : ℝ, 0 < τ ∧ 4*τ < min B (1/2-B) ∧
    ∀ U : Height, ∀ b j : Field2, Modified H U τ → trace B τ U → Primitive U b j →
      ∀ c < τ/24, ∀ᶠ t in 𝓝[>] (0:ℝ), c < integral B R b j t / t := by
  obtain ⟨τ,hp,hsmall,drop⟩ := inserted_drop hB hC ht hs hd hv hmid ha
  refine ⟨τ,hp,hsmall,?_⟩
  intro U b j hm hu hi
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp hsmall
  have l : -2*B < -τ/4 := by linarith
  have r : τ/4 < 1-2*B := by linarith
  refine lower hc hi hp hsmall ?_ ?_ ?_ ?_ (drop U hm)
  · rw [hu _ (by constructor <;> linarith)]
    unfold CornerDrop.plane
    rw [min_eq_left (by linarith : (_:ℝ) ≤ 0), min_eq_left (by linarith)]
    ring
  · rw [hu _ (by constructor <;> linarith)]
    unfold CornerDrop.plane
    rw [min_eq_left (by linarith : (_:ℝ) ≤ 0), min_eq_left (by linarith)]
    ring
  · rw [hu _ (by constructor <;> linarith)]
    unfold CornerDrop.plane
    rw [min_eq_right (by linarith : (0:ℝ) ≤ _), min_eq_left (by linarith)]
  · rw [hu _ (by constructor <;> linarith)]
    unfold CornerDrop.plane
    rw [min_eq_right (by linarith : (0:ℝ) ≤ _), min_eq_left (by linarith)]

end
end IceEntropy.PlanarResponse
