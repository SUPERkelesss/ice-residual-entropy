module

public import IceEntropy.GibbsDomain
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

public section
namespace IceEntropy.PairGraph
open Grid3 GridIce Finset

private theorem constant_sample (D : Finset Cell) (h : Tilt) (x : Row) (e : total x = 2) :
    ∃ Y : Table diamond D, energy D h Y.val = work h (fun i => ((x i).toNat : ℝ)) * D.card := by
  let X : Bits := fun p => if p ∈ edges diamond D then x p.2 else false
  have hx : Sample diamond D X := by
    constructor
    · intro v hv
      have eq : row diamond X v = x := by
        funext i
        simp only [row,Function.comp_apply,X,ite_eq_left (socket_mem diamond D hv i),socket_snd]
      rwa [eq]
    · intro p hp
      exact ite_eq_right hp
  refine ⟨⟨X,hx⟩,?_⟩
  unfold energy
  rw [sum_congr rfl (g := fun _ => work h (fun i => ((x i).toNat : ℝ))) (fun y hy => ?_),
    sum_const,nsmul_eq_mul,mul_comm]
  refine sum_congr rfl fun i _ => ?_
  have mem : (y,i) ∈ edges diamond D := (mem_edges diamond D _).mpr (.inl hy)
  simp only [flow,X,ite_eq_left mem]

private theorem energy_lower (D : Finset Cell) (h : Tilt) (X : Table diamond D) :
    energy D h X.val ≤ freeLog D h := by
  rw [freeLog,Real.le_log_iff_exp_le (part_pos _ _ _)]
  exact single_le_sum (f := fun Y : Table diamond D => Real.exp (energy D h Y.val))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ X)

theorem vertex_lower (h : Tilt) (x : Row) (e : total x = 2) :
    work h (fun i => ((x i).toNat : ℝ)) ≤ bulkP h := by
  apply le_ciInf
  intro n
  obtain ⟨Y,eq⟩ := constant_sample (cube 0 n) h x e
  exact (le_div_iff₀ (vol_pos n)).mpr (eq.symm.trans_le (energy_lower _ h Y))

theorem support_zero (h a : Tilt) (ha : a ∈ domain) : work h a ≤ bulkP h := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h univ_nonempty
  have nonempty : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    decide
  obtain ⟨j,hj,top⟩ := exists_max_image _ h nonempty
  have ne := (mem_erase.mp hj).1
  let S : Finset (Fin 4) := {i,j}
  let x : Row := fun k => decide (k ∈ S)
  have bit (k : Fin 4) : (x k).toNat = if k ∈ S then 1 else 0 := by
    by_cases hk : k ∈ S <;> simp [x,hk]
  have two : total x = 2 := by
    simp only [total,bit,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [S,ne.symm]
  let v : Tilt := fun k => (x k).toNat
  have sv : ∑ k, v k = 2 := by
    unfold v
    rw [← Nat.cast_sum,show ∑ k, (x k).toNat = 2 from two]
    norm_num
  have le : (∑ k, (h k-h j)*a k) ≤ ∑ k, (h k-h j)*v k := by
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ S
    · have pos : h j ≤ h k := by
        rcases mem_insert.mp hk with rfl|e
        · exact hi _ (mem_univ _)
        · rw [mem_singleton.mp e]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr pos)
      simpa only [v,bit,ite_eq_left hk,Nat.cast_one] using (ha.1 k).2
    · have neg := top k (mem_erase.mpr ⟨fun e => hk (e.symm ▸ mem_insert_self i {j}),mem_univ _⟩)
      apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr neg)
      simpa only [v,bit,ite_eq_right hk,Nat.cast_zero] using (ha.1 k).1
  simp only [sub_mul,sum_sub_distrib,← mul_sum,ha.2,sv] at le
  exact (sub_le_sub_iff_right _).mp le |>.trans (vertex_lower h x two)

end IceEntropy.PairGraph
