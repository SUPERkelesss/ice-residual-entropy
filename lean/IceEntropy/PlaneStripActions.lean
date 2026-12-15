module

public import IceEntropy.PlaneOrder
public import IceEntropy.PlaneScale
public import IceEntropy.PlaneShift

public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral

variable {a b l r s : ℝ} {L U : P → ℝ}

theorem Dirichlet.dilate (hl : l < r) (hs : 0 < s)
    (h : Dirichlet a b L (Ico l r ×ˢ Ioi 0) U) :
    Dirichlet a b L (Ico (s*l) (s*r) ×ˢ Ioi 0) (scale s U) := by
  refine ⟨⟨h.lip.scale hs,fun _ _ => rfl⟩,(finite_scale_strip hs L U l r).mpr h.finite,?_⟩
  rintro V ⟨v,e⟩ i
  let W := scale s⁻¹ V
  have inv : scale s W = V := by
    rw [show W = scale s⁻¹ V from rfl,← scale_mul,mul_inv_cancel₀ hs.ne',scale_one]
  have iw := (finite_scale_strip hs L W l r).mp (by rwa [inv])
  have bd : EqOn U W (frontier (Ico l r ×ˢ Ioi 0)) := by
    rw [strip_frontier hl]
    rw [strip_frontier (mul_lt_mul_of_pos_left hl hs)] at e
    rintro ⟨x,z⟩ hp
    have he : scale s U (s*x,s*z) = V (s*x,s*z) := by
      apply e
      rcases hp with ⟨hx,hz⟩ | ⟨hx,hz⟩
      · change z = 0 at hz
        exact .inl ⟨⟨mul_le_mul_of_nonneg_left hx.1 hs.le,
          mul_le_mul_of_nonneg_left hx.2 hs.le⟩,by simp [hz]⟩
      · change x = l ∨ x = r at hx
        exact .inr ⟨hx.imp (congrArg (s*·)) (congrArg (s*·)),mul_nonneg hs.le hz⟩
    simp only [scale,mul_div_cancel_left₀ _ hs.ne'] at he
    simp only [W,scale,div_inv_eq_mul,mul_comm x s,mul_comm z s,← he,inv_mul_cancel_left₀ hs.ne']
  have le := h.2.2 W ⟨v.scale (inv_pos.mpr hs),bd⟩ iw
  rw [← inv,energy_scale_strip hs,energy_scale_strip hs]
  exact mul_le_mul_of_nonneg_left le (sq_nonneg _)

private theorem strip_shift (l r t : ℝ) (L U : P → ℝ) :
    (FiniteCost L (Ico (l-t) (r-t) ×ˢ Ioi 0) (shift t 0 U) ↔
      FiniteCost L (Ico l r ×ˢ Ioi 0) U) ∧
    energy L (Ico (l-t) (r-t) ×ˢ Ioi 0) (shift t 0 U) =
      energy L (Ico l r ×ˢ Ioi 0) U := by
  let f := fun p : P => p + (t,0)
  have emb : MeasurableEmbedding f := (MeasurableEquiv.addRight (t,(0:ℝ))).measurableEmbedding
  have mp : MeasurePreserving f μ μ := measurePreserving_add_right μ (t,0)
  have pre : f ⁻¹' (Ico l r ×ˢ Ioi (0:ℝ)) = Ico (l-t) (r-t) ×ˢ Ioi (0:ℝ) := by
    ext p
    simp [f,lt_sub_iff_add_lt]
  have eq : cost L (shift t 0 U) = cost L U ∘ f := by
    funext ⟨x,z⟩
    simp [cost,slope_shift,f,Prod.mk_add_mk]
  have mp' := mp.restrict_preimage_emb emb (Ico l r ×ˢ Ioi (0:ℝ))
  rw [pre] at mp'
  unfold FiniteCost IntegrableOn energy
  rw [eq]
  exact ⟨mp'.integrable_comp_emb emb,mp'.integral_comp emb _⟩

theorem Dirichlet.translate (hl : l < r) (h : Dirichlet a b L (Ico l r ×ˢ Ioi 0) U)
    (t : ℝ) : Dirichlet a b L (Ico (l-t) (r-t) ×ˢ Ioi 0) (shift t 0 U) := by
  obtain ⟨fi,en⟩ := strip_shift l r t L U
  refine ⟨⟨h.lip.shift t 0,fun _ _ => rfl⟩,fi.mpr h.finite,?_⟩
  rintro V ⟨v,e⟩ i
  let W := shift (-t) 0 V
  have inv : shift t 0 W = V := by funext p; simp [W,shift]
  have iw := (strip_shift l r t L W).1.mp (by rwa [inv])
  have bd : EqOn U W (frontier (Ico l r ×ˢ Ioi 0)) := by
    rw [strip_frontier hl]
    rw [strip_frontier (sub_lt_sub_right hl t)] at e
    rintro ⟨x,z⟩ hp
    have he : shift t 0 U (x-t,z) = V (x-t,z) := by
      apply e
      rcases hp with ⟨hx,hz⟩ | ⟨hx,hz⟩
      · exact .inl ⟨⟨sub_le_sub hx.1 le_rfl,sub_le_sub hx.2 le_rfl⟩,hz⟩
      · change x = l ∨ x = r at hx
        exact .inr ⟨hx.imp (congrArg (·-t)) (congrArg (·-t)),hz⟩
    simpa [shift,W,sub_eq_add_neg] using he
  rw [en,← inv,(strip_shift l r t L W).2]
  exact h.2.2 W ⟨v.shift (-t) 0,bd⟩ iw

end IceEntropy.PlaneClass
