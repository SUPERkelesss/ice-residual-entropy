module

public import IceEntropy.LogMin
public import IceEntropy.LogReserve

/-! Lattice envelopes and compact strict competitors in logarithmic coordinates. -/

@[expose] public section
namespace IceEntropy.LogEnvelope
open Set MeasureTheory LogGeometry SlabIntegral LogReserve AngularDomination
noncomputable section

def Safe (a b : ℝ) (U : P → ℝ) : Prop :=
  LocallyLipschitz U ∧ ∃ d : LogGeometry.Field, Measurable d ∧ IsGradient U d ∧
    ∀ x, d x ∈ rect a b

variable {u v a b R δ : ℝ} {p q : ℝ → ℝ} {U V : P → ℝ}

theorem Safe.min (hU : Safe a b U) (hV : Safe a b V) :
    Safe a b (fun x => min (U x) (V x)) := by
  obtain ⟨lu,d,md,hd,bd⟩ := hU
  obtain ⟨lv,e,me,he,be⟩ := hV
  obtain ⟨hl,hg⟩ := LogMin.minimum lu lv hd he
  refine ⟨hl,_,Measurable.ite (measurableSet_le lu.continuous.measurable
    lv.continuous.measurable) md me,hg,fun x => ?_⟩
  split <;> first | exact bd x | exact be x

theorem Safe.max (hU : Safe a b U) (hV : Safe a b V) :
    Safe a b (fun x => max (U x) (V x)) := by
  obtain ⟨lu,d,md,hd,bd⟩ := hU
  obtain ⟨lv,e,me,he,be⟩ := hV
  obtain ⟨hl,hg⟩ := LogMin.maximum lu lv hd he
  refine ⟨hl,_,Measurable.ite (measurableSet_le lv.continuous.measurable
    lu.continuous.measurable) md me,hg,fun x => ?_⟩
  split <;> first | exact bd x | exact be x

theorem comparison (lU : LocallyLipschitz U) (dU : IsGradient U (base p q))
    (mp : Measurable p) (mq : Measurable q) (hbase : ∀ᵐ x ∂μ, base p q x ∈ rect a b)
    (hV : Safe (a-δ) (b-δ) V) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hi : Icc u v ⊆ Icc (-R) R) (hin : ∀ x, band u v 0 x → V x < U x)
    (hout : ∀ x, x ∉ box R 0 → U x ≤ V x) :
    ∃ z, Strict u v a b R δ p q z := by
  obtain ⟨lV,d,md,hd,bd⟩ := hV
  obtain ⟨hl,hg⟩ := LogMin.minimum lU lV dU hd
  let m := fun x => if U x ≤ V x then base p q x else d x
  let z := m - base p q
  have mb : Measurable (base p q) :=
    (mp.comp measurable_fst).prodMk (mq.comp measurable_fst)
  have mm : Measurable m :=
    Measurable.ite (measurableSet_le lU.continuous.measurable lV.continuous.measurable) mb md
  refine ⟨z,hR,hi,hδ,⟨mm.sub mb,_,?_,hl.sub lU,LogMin.sub hg dU⟩,?_⟩
  · have hb : IsCompact (box R 0) := isCompact_Icc.prod isCompact_Icc
    apply hb.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hb.isClosed
    intro x hx
    by_contra hn
    exact hx (show min (U x) (V x) - U x = 0 by rw [min_eq_left (hout x hn),sub_self])
  · filter_upwards [hbase] with x hx
    have hz : base p q x + z x = m x := add_sub_cancel _ _
    rw [hz]
    refine ⟨?_,?_,?_⟩
    · unfold m
      split
      · exact hx
      · exact ⟨(bd x).1.trans (sub_le_self _ hδ.le),(bd x).2.trans (sub_le_self _ hδ.le)⟩
    · intro hn
      simp [z,m,hout x hn]
    · intro hb e he
      rw [show m x = d x from ite_eq_right (not_le.mpr (hin x hb))]
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at he
      obtain ⟨h1,h2⟩ := max_le_iff.mp he
      exact ⟨(abs_add_le _ _).trans ((add_le_add (bd x).1 h1).trans (sub_add_cancel a δ).le),
        (abs_add_le _ _).trans ((add_le_add (bd x).2 h2).trans (sub_add_cancel b δ).le)⟩

end
end IceEntropy.LogEnvelope
