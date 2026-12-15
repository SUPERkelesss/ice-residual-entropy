module

public import IceEntropy.DiamondExcess
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all IceEntropy.SquareCost

/-! The regular height selection after TR (11). The horizontal measure
can be any finite measure. The caller can exclude an arbitrary null set
of heights, in particular the exceptional slices for trace identities. -/

@[expose] public section
namespace IceEntropy.DiamondBackground
open SquareCost PairGraph Set MeasureTheory Filter
noncomputable section

def Controls (δ ε d : ℝ) : Prop :=
  ∀ b ∈ J, ∀ g : ℝ, |g| < δ → ∀ ξ, Supports b g ξ → ∀ a ∈ domain,
    |a 3 - 1/2 - b| ≤ ε + excess b g ξ a / d

theorem vertical_control : ∃ δ > 0, ∀ ε > 0, ∃ d > 0, Controls δ ε d := by
  obtain ⟨δ,hδ,gap⟩ := uniform_gap
  refine ⟨δ,hδ,fun ε he => ?_⟩
  obtain ⟨d,hd,h⟩ := gap ε he
  refine ⟨d,hd,?_⟩
  intro b hb g hg ξ hs a ha
  rcases lt_or_ge (dist (reference b g) a) ε with lt|ge
  · have l := (dist_le_pi_dist (reference b g) a 3).trans_lt lt
    rw [dist_comm,Real.dist_eq] at l
    change |a 3 - (1/2+b)| < ε at l
    rw [← sub_add_eq_sub_sub]
    exact l.le.trans (le_add_of_nonneg_right (div_nonneg (excess_nonneg hs ha) hd.le))
  have e : 1 ≤ excess b g ξ a / d := (one_le_div hd).mpr (h b hb g hg ξ hs a ha ge)
  have bound : |a 3 - 1/2 - b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(ha.1 3).1,(ha.1 3).2,hb.1,hb.2]
  exact bound.trans (e.trans (le_add_of_nonneg_left he.le))

abbrev band (H : ℝ) := (volume : Measure ℝ).restrict (Icc H (2*H))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {H C δ ε d g : ℝ}

/-- Fubini followed by the first moment bound, retaining the good heights. -/
theorem regular_height (hH : 0 < H) {E : ℝ × X → ℝ} (hi : Integrable E ((band H).prod μ))
    (budget : (∫ p, E p ∂(band H).prod μ) ≤ C)
    {P : ℝ → Prop} (good : ∀ᵐ z ∂band H, P z) :
    ∃ z ∈ Icc H (2*H), P z ∧ Integrable (fun x => E (z,x)) μ ∧
      (∫ x, E (z,x) ∂μ) ≤ C / H := by
  have mass : (band H).real univ = H := by
    rw [band,measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have pos : band H ≠ 0 := by
    intro e
    rw [e] at mass
    simp at mass
    linarith
  have ok := (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc H (2*H))
    measurableSet_Icc).and (good.and hi.prod_right_ae)
  obtain ⟨z,hz,le⟩ := exists_notMem_null_le_average pos hi.integral_prod_left (ae_iff.mp ok)
  have p := of_not_not (show ¬ ¬ _ from hz)
  refine ⟨z,p.1,p.2.1,p.2.2,le.trans ?_⟩
  rw [average_eq,mass,smul_eq_mul,← integral_prod E hi,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right budget hH.le

/-- The integral bound is required only on [H,2H]. The parameter δ
and the constants d(ε) from `vertical_control` are independent of H. -/
theorem good_slice (control : Controls δ ε d) (hd : 0 < d) (hg : |g| < δ) (hH : 0 < H)
    {A : ℝ × X → Tilt} {B ξ : X → ℝ}
    (admissible : ∀ᵐ p ∂(band H).prod μ,
      B p.2 ∈ J ∧ Supports (B p.2) g (ξ p.2) ∧ A p ∈ domain)
    (hi : Integrable (fun p => excess (B p.2) g (ξ p.2) (A p)) ((band H).prod μ))
    (hv : Integrable (fun p => |A p 3 - 1/2 - B p.2|) ((band H).prod μ))
    (budget : (∫ p, excess (B p.2) g (ξ p.2) (A p) ∂(band H).prod μ) ≤ C)
    {P : ℝ → Prop} (good : ∀ᵐ z ∂band H, P z) :
    ∃ z ∈ Icc H (2*H), P z ∧
      (∫ x, |A (z,x) 3 - 1/2 - B x| ∂μ) ≤ ε * μ.real univ + C / (H*d) := by
  obtain ⟨z,hz,⟨ok,iv,ha⟩,ie,le⟩ := regular_height hH hi budget
    (good.and (hv.prod_right_ae.and (Measure.ae_ae_of_ae_prod admissible)))
  refine ⟨z,hz,ok,?_⟩
  have bound := integral_mono_ae iv ((integrable_const ε).add (ie.div_const d))
    (ha.mono fun x h => control _ h.1 g hg _ h.2.1 _ h.2.2)
  simp only [Pi.add_apply] at bound
  rw [integral_add (integrable_const ε) (ie.div_const d),integral_const,smul_eq_mul,
    integral_div,mul_comm _ ε] at bound
  rw [div_mul_eq_div_div]
  exact bound.trans (add_le_add le_rfl (div_le_div_of_nonneg_right le hd.le))

end
end IceEntropy.DiamondBackground
