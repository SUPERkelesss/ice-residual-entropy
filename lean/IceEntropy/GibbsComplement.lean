module

public import IceEntropy.GibbsLimit

public section
namespace IceEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology
noncomputable section

private theorem total_neg : ∀ x : Row, total x = 2 → total (fun i => !(x i)) = 2 := by
  decide +kernel

private def swapBits (D : Finset Cell) (X : Table diamond D) : Table diamond D := by
  let Y := fun e => if e ∈ edges diamond D then !(X.val e) else false
  refine ⟨Y,?_,fun e he => ite_eq_right he⟩
  intro v hv
  have eq : row diamond Y v = fun i => !(row diamond X.val v i) := by
    funext i
    exact ite_eq_left (socket_mem diamond D hv i)
  rw [eq]
  exact total_neg _ (X.property.1 v hv)

private theorem swap_twice (D : Finset Cell) : Function.Involutive (swapBits D) := by
  intro X
  apply Subtype.ext
  funext e
  by_cases he : e ∈ edges diamond D
  · simp only [swapBits,ite_eq_left he,Bool.not_not]
  · simp only [swapBits,ite_eq_right he,X.property.2 e he]

private theorem swap_energy (D : Finset Cell) (h : Tilt) (X : Table diamond D) :
    energy D (-h) (swapBits D X).val = energy D h X.val - D.card * ∑ i, h i := by
  unfold energy
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (x,i) ∈ edges diamond D := (mem_edges diamond D _).mpr (.inl hx)
  simp only [flow,swapBits,ite_eq_left he,Pi.neg_apply]
  cases X.val (x,i) <;> simp

private theorem swap_log (D : Finset Cell) (h : Tilt) :
    freeLog D (-h) = freeLog D h - D.card * ∑ i, h i := by
  let E : Equiv.Perm (Table diamond D) := ⟨swapBits D,swapBits D,swap_twice D,swap_twice D⟩
  have eq : part diamond D (-h) = part diamond D h / Real.exp (D.card * ∑ i, h i) := by
    unfold part
    rw [← Equiv.sum_comp E]
    simp only [show ∀ X, E X = swapBits D X from fun _ => rfl,
      swap_energy,Real.exp_sub,div_eq_mul_inv,← sum_mul]
  rw [freeLog,freeLog,eq,Real.log_div (part_pos _ _ _).ne' (Real.exp_pos _).ne',Real.log_exp]

theorem complement_pressure (n : ℕ) (h : Tilt) :
    pressure n (-h) = pressure n h - ∑ i, h i := by
  rw [pressure,pressure,swap_log,sub_div]
  change _ - vol n * _ / vol n = _
  rw [mul_div_cancel_left₀ _ (vol_pos n).ne']

theorem bulkP_neg (h : Tilt) : bulkP (-h) = bulkP h - ∑ i, h i := by
  exact tendsto_nhds_unique (pressure_limit (-h))
    (((pressure_limit h).sub_const (∑ i, h i)).congr (fun n => (complement_pressure n h).symm))

end
end IceEntropy.PairGraph
