module

public import IceEntropy.EndpointAverage
public import IceEntropy.ResponseLaw
public import IceEntropy.InsertedPlane
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all IceEntropy.SquareCost
import Mathlib.Tactic.FieldSimp

/-! Ordinary Lebesgue averages in the rectangles of PC §5.2.
All feasibility and comparison assumptions are local to the rectangle. -/

@[expose] public section
namespace IceEntropy.RectangleAverage
open MeasureTheory Set EndpointAverage ResponseLaw SquareCost
noncomputable section

abbrev Field2 := ℝ × ℝ → ℝ
def box (l r t : ℝ) := Icc l r ×ˢ Icc 0 t
abbrev μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

def avg (l r t : ℝ) (f : Field2) : ℝ :=
  (∫ p in box l r t, f p ∂μ) / ((r-l)*t)

variable {l r t : ℝ} {f b j q : Field2} {C : Cost} {R : ℝ → ℝ → ℝ}

theorem measurable_box : MeasurableSet (box l r t) := measurableSet_Icc.prod measurableSet_Icc

theorem finite_box : μ (box l r t) < ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem avg_z_first (hf : IntegrableOn f (box l r t) μ) :
    avg l r t f = (∫ x in Icc l r, ∫ z in Icc 0 t, f (x,z)) / ((r-l)*t) := by
  rw [avg,box,setIntegral_prod f hf]

theorem avg_x_first (hf : IntegrableOn f (box l r t) μ) :
    avg l r t f = (∫ z in Icc 0 t, ∫ x in Icc l r, f (x,z)) / ((r-l)*t) := by
  unfold avg box μ
  unfold IntegrableOn box μ at hf
  rw [← Measure.prod_restrict] at hf ⊢
  rw [integral_prod_symm f hf]

theorem affine (hl : l < r) (ht : 0 < t)
    (hb : IntegrableOn b (box l r t) μ) (hj : IntegrableOn j (box l r t) μ)
    (hq : IntegrableOn q (box l r t) μ) (a c d : ℝ)
    (h : ∀ p ∈ box l r t, a + c*b p + d*j p ≤ q p) :
    a + c*avg l r t b + d*avg l r t j ≤ avg l r t q := by
  have ha : IntegrableOn (fun _ => a) (box l r t) μ := integrableOn_const finite_box.ne
  have hc := hb.const_mul c
  have hd := hj.const_mul d
  have he := setIntegral_mono_on ((ha.add hc).add hd) hq measurable_box h
  have area : (∫ _p in box l r t, a ∂μ) = (r-l)*t*a := by
    rw [setIntegral_const,Measure.real,box,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hl.le),sub_zero,
      ENNReal.toReal_ofReal ht.le,smul_eq_mul]
  rw [integral_add' (ha.add hc) hd,integral_add' ha hc,area,integral_const_mul,
    integral_const_mul] at he
  unfold avg
  have hp := mul_pos (sub_pos.mpr hl) ht
  field_simp
  linarith only [he]

theorem respects (hl : l < r) (ht : 0 < t)
    (hb : IntegrableOn b (box l r t) μ) (hq : IntegrableOn q (box l r t) μ) :
    RespectsBounds b q (avg l r t b) (avg l r t q) := by
  intro a c h
  simpa using affine hl ht hb hb hq a c 0 (fun p _ => by simpa using h p)

structure Fields (l r t : ℝ) (b j : Field2) : Prop where
  mb : Measurable b
  mj : Measurable j
  range : ∀ p ∈ box l r t, b p ∈ Icc 0 (1/2) ∧ j p ∈ Icc (-1) 1

theorem Fields.mem (h : Fields l r t b j) (p) (hp : p ∈ box l r t) :
    (b p,j p) ∈ Rectangle := by
  obtain ⟨⟨bl,bu⟩,hj⟩ := h.range p hp
  exact ⟨⟨(by norm_num : -(1/2:ℝ) ≤ 0).trans bl,bu⟩,hj⟩

theorem Fields.integrable (h : Fields l r t b j)
    (hc : CostContinuous C) (ho : Optimizes C R) :
    IntegrableOn b (box l r t) μ ∧ IntegrableOn j (box l r t) μ ∧
      IntegrableOn (fun p => R (b p) (j p)) (box l r t) μ := by
  classical
  have hc' := ResponseLaw.continuous hc ho
  have hk : IsCompact Rectangle := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc'
  let F := Rectangle.piecewise (fun p : ℝ × ℝ => R p.1 p.2) (fun _ => 0)
  have hm : Measurable F :=
    hc'.measurable_piecewise continuousOn_const hk.measurableSet
  have m : Measurable (fun p => F (b p,j p)) := hm.comp (h.mb.prodMk h.mj)
  refine ⟨IntegrableOn.of_bound finite_box h.mb.aestronglyMeasurable 1 ?_,
    IntegrableOn.of_bound finite_box h.mj.aestronglyMeasurable 1 ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurable_box] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (h.range p hp).1.1]
    linarith [(h.range p hp).1.2]
  · filter_upwards [ae_restrict_mem measurable_box] with p hp
    exact abs_le.mpr (h.range p hp).2
  · refine IntegrableOn.of_bound finite_box (m.aestronglyMeasurable.congr ?_) M ?_
    · filter_upwards [ae_restrict_mem measurable_box] with p hp
      exact piecewise_eq_of_mem _ _ _ (h.mem p hp)
    · filter_upwards [ae_restrict_mem measurable_box] with p hp
      exact hM _ (h.mem p hp)

theorem response (hl : l < r) (ht : 0 < t) (h : Fields l r t b j)
    (hc : CostContinuous C) (ho : Optimizes C R) :
    RespectsBounds b (fun p => R (b p) (j p)) (avg l r t b)
      (avg l r t (fun p => R (b p) (j p))) ∧
    2*avg l r t b/3 + avg l r t j - 1 ≤ avg l r t (fun p => R (b p) (j p)) := by
  obtain ⟨ib,ij,iq⟩ := h.integrable hc ho
  refine ⟨respects hl ht ib iq,?_⟩
  have hle := affine hl ht ib ij iq (-1) (2/3) 1 (fun p hp => by
    linarith only [ResponseLaw.lift hc ho (h.mem p hp)])
  linarith only [hle]

end
end IceEntropy.RectangleAverage
