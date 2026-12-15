module

public import IceEntropy.RectangleAverage
import Mathlib.Tactic.FieldSimp

/-! Rectangle averages of horizontal slope and vertical drop. The
line identities need hold only almost everywhere in the other variable. -/

@[expose] public section
namespace IceEntropy.HeightAverage
open MeasureTheory Set Filter Topology RectangleAverage CornerScaling
noncomputable section

structure Primitive (U : Height) (b j : Field2) : Prop where
  mb : Measurable b
  mj : Measurable j
  range : ∀ p, b p ∈ Icc 0 (1/2) ∧ j p ∈ Icc (-1) 1
  change : ∀ x t, 0 ≤ t → |U x t - U x 0| ≤ t
  horizontal : ∀ l r, l < r → ∀ᵐ z : ℝ, 0 ≤ z →
    (∫ x in Icc l r, b (x,z)) = U r z - U l z
  vertical : ∀ t, 0 < t → ∀ᵐ x : ℝ,
    (∫ z in Icc 0 t, j (x,z)) = U x 0 - U x t

variable {U : Height} {b j : Field2} (h : Primitive U b j) {l r t : ℝ}
include h

theorem Primitive.fields (l r t : ℝ) : Fields l r t b j :=
  ⟨h.mb,h.mj,fun p _ => h.range p⟩

theorem Primitive.integrable (l r t : ℝ) :
    IntegrableOn b (box l r t) μ ∧ IntegrableOn j (box l r t) μ := by
  refine ⟨IntegrableOn.of_bound finite_box h.mb.aestronglyMeasurable 1 ?_,
    IntegrableOn.of_bound finite_box h.mj.aestronglyMeasurable 1 ?_⟩
  · filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (h.range p).1.1]
    linarith [(h.range p).1.2]
  · filter_upwards with p
    exact abs_le.mpr (h.range p).2

omit h in
private theorem const_integral (hl : l ≤ r) (c : ℝ) :
    (∫ _x in Icc l r, c) = (r-l)*c := by
  rw [setIntegral_const,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hl),smul_eq_mul]

theorem first_bounds (hl : l < r) (ht : 0 < t) :
    (U r 0 - U l 0 - 2*t)/(r-l) ≤ avg l r t b ∧
      avg l r t b ≤ (U r 0 - U l 0 + 2*t)/(r-l) := by
  have hb := (h.integrable l r t).1
  rw [avg_x_first hb]
  unfold IntegrableOn box μ at hb
  rw [← Measure.prod_restrict] at hb
  let f := fun z => ∫ x in Icc l r, b (x,z)
  have hf : IntegrableOn f (Icc 0 t) := hb.integral_prod_right
  let u := U r 0 - U l 0
  have hbound : ∀ᵐ z : ℝ, z ∈ Icc 0 t → u - 2*t ≤ f z ∧ f z ≤ u + 2*t := by
    filter_upwards [h.horizontal l r hl] with z hz
    intro hzt
    obtain ⟨ll,lu⟩ := abs_le.mp (h.change l z hzt.1)
    obtain ⟨rl,ru⟩ := abs_le.mp (h.change r z hzt.1)
    unfold f u
    rw [hz hzt.1]
    constructor <;> linarith [hzt.2]
  have fin : volume (Icc 0 t) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have low := setIntegral_mono_on_ae (integrableOn_const (C := u-2*t) fin) hf measurableSet_Icc
    (hbound.mono fun z hz hzt => (hz hzt).1)
  have high := setIntegral_mono_on_ae hf (integrableOn_const (C := u+2*t) fin) measurableSet_Icc
    (hbound.mono fun z hz hzt => (hz hzt).2)
  rw [const_integral ht.le,sub_zero] at low high
  have hr := sub_pos.mpr hl
  change (u-2*t)/(r-l) ≤ (∫ z in Icc 0 t, f z) / ((r-l)*t) ∧
    (∫ z in Icc 0 t, f z) / ((r-l)*t) ≤ (u+2*t)/(r-l)
  constructor <;> field_simp <;> linarith only [low,high]

theorem first_limit (hl : l < r) :
    Tendsto (fun t => avg l r t b) (𝓝[>] 0) (𝓝 ((U r 0 - U l 0)/(r-l))) := by
  have hz : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id.const_mul (2 : ℝ)) (a := 0))
  have hm := (hz.const_sub (U r 0 - U l 0)).div_const (r-l)
  have hp := (hz.const_add (U r 0 - U l 0)).div_const (r-l)
  rw [sub_zero] at hm
  rw [add_zero] at hp
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp
    (pos.mono fun _ ht => (first_bounds h hl ht).1)
    (pos.mono fun _ ht => (first_bounds h hl ht).2)

theorem second_lower (hl : l < r) (ht : 0 < t) (d : ℝ)
    (hd : ∀ x ∈ Icc l r, d ≤ (U x 0 - U x t)/t) : d ≤ avg l r t j := by
  have hj := (h.integrable l r t).2
  rw [avg_z_first hj,le_div_iff₀ (mul_pos (sub_pos.mpr hl) ht)]
  unfold IntegrableOn box μ at hj
  rw [← Measure.prod_restrict] at hj
  rw [show d*((r-l)*t) = (r-l)*(d*t) by ring,← const_integral hl.le]
  apply setIntegral_mono_on_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    hj.integral_prod_left measurableSet_Icc
  filter_upwards [h.vertical t ht] with x hx
  intro hxr
  rw [hx]
  exact (le_div_iff₀ ht).mp (hd x hxr)

end
end IceEntropy.HeightAverage
