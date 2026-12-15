module

public import IceEntropy.FlowBoundary

public section
namespace IceEntropy.FlowHall
open Finset

theorem tiles {V E I : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype I]
    (l r : E → V) (T J : I → Finset E) (W : Finset E) (g : E → ℝ)
    (S : Finset V) (C : ℝ) (hc : 0 ≤ C)
    (part : ∀ e, g e ≠ 0 → ∃! i, e ∈ T i)
    (sub : ∀ i, J i ⊆ W) (disj : Pairwise (Function.onFun Disjoint J))
    (cost : ∀ i, ∑ e ∈ T i, |g e| ≤ C)
    (localEq : ∀ i, Disjoint (border l r S) (J i) →
      ∀ e ∈ T i, ∀ d ∈ T i, (r e ∈ S ↔ r d ∈ S)) :
    |∑ e, if r e ∈ S then g e else 0| ≤
      (∑ i, |∑ e ∈ T i, g e|) + C * (border l r S ∩ W).card := by
  classical
  let F := fun e => if r e ∈ S then g e else 0
  let B := border l r S
  let K := fun i => B ∩ J i
  have splitSum : ∑ e, F e = ∑ i, ∑ e ∈ T i, F e := by
    have rewrite (i : I) : ∑ e ∈ T i, F e = ∑ e, if e ∈ T i then F e else 0 := by
      symm
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [rewrite]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : g e = 0
    · simp [F,he]
    obtain ⟨i,hi,unique⟩ := part e he
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [hi]
    · intro j _ ne
      simp [show e ∉ T j from fun h => ne (unique j h)]
  have localBound (i : I) : |∑ e ∈ T i, F e| ≤
      |∑ e ∈ T i, g e| + C * (K i).card := by
    by_cases hd : Disjoint B (J i)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      by_cases hit : ∃ e ∈ T i, r e ∈ S
      · obtain ⟨e,he,hs⟩ := hit
        have eq : ∑ d ∈ T i, F d = ∑ d ∈ T i, g d :=
          sum_congr rfl fun d h => by simp [F,(localEq i hd e he d h).mp hs]
        exact le_of_eq (congrArg abs eq)
      · have eq : ∑ d ∈ T i, F d = 0 :=
          sum_eq_zero fun d h => by simp [F,show r d ∉ S from fun hs => hit ⟨d,h,hs⟩]
        rw [eq,abs_zero]
        exact abs_nonneg _
    · obtain ⟨e,hb,hj⟩ := not_disjoint_iff.mp hd
      have hp : 1 ≤ ((K i).card : ℝ) := by
        exact_mod_cast (card_pos.mpr (show (K i).Nonempty from ⟨e,mem_inter.mpr ⟨hb,hj⟩⟩))
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
        ((cost i).trans ((le_mul_of_one_le_right hc hp).trans (le_add_of_nonneg_left (abs_nonneg _)))))
      intro d _
      unfold F
      split <;> simp
  have kd : (↑(univ : Finset I) : Set I).PairwiseDisjoint K := by
    intro i _ j _ ne
    exact (disj ne).mono inter_subset_right inter_subset_right
  have ks : univ.biUnion K ⊆ B ∩ W := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact mem_inter.mpr ⟨(mem_inter.mp hi).1,sub i (mem_inter.mp hi).2⟩
  have kc := card_le_card ks
  rw [card_biUnion kd] at kc
  change |∑ e, F e| ≤ _
  rw [splitSum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => localBound i).trans ?_)
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast kc) hc)

end IceEntropy.FlowHall
