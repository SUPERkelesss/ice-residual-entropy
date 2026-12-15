module

public import IceEntropy.GibbsLocked

@[expose] public section
namespace IceEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology Real
noncomputable section

def frozen (n : ℕ) (h : Tilt) := Real.log (lockSum (cube 0 n) h) / vol n

theorem face_le (n : ℕ) (h : Tilt) : faceScore h ≤ frozen n h :=
  le_of_tendsto_of_tendsto (freeze h) (boost_limit n h)
    (Eventually.of_forall fun t => sub_le_sub (pressure_ge n (boost h t)) le_rfl)

theorem frozen_le (n : ℕ) (h : Tilt) (t : ℝ) :
    frozen n h ≤ pressure n (boost h t) - t := by
  let D := cube 0 n
  have b : lockSum D h ≤ part diamond D (boost h t) / exp (t*vol n) := by
    unfold lockSum part
    rw [div_eq_mul_inv,sum_mul]
    refine sum_le_sum fun X _ => ?_
    split
    next l =>
      have eq : energy D (boost h t) X.val = energy D h X.val + t*vol n := by
        simp only [energy,boost,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
          mem_univ,ite_true]
        congr 1
        rw [sum_congr rfl (g := fun _ => t) (fun x hx => by simp [flow,l x hx]),
          sum_const,nsmul_eq_mul,mul_comm]
        rfl
      rw [eq,exp_add,mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',mul_one]
    next => exact mul_nonneg (exp_pos _).le (inv_nonneg.mpr (exp_pos _).le)
  have e := log_le_log (lock_pos D h) b
  rw [log_div (part_pos _ _ _).ne' (exp_pos _).ne',log_exp] at e
  rw [frozen,pressure,freeLog,div_le_iff₀ (vol_pos n),sub_mul,div_mul_cancel₀ _ (vol_pos n).ne']
  exact e

theorem frozen_limit (h : Tilt) :
    Tendsto (fun n => frozen n h) atTop (𝓝 (faceScore h)) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (face_le n h),?_⟩
  intro b hb
  obtain ⟨t,ht⟩ := ((freeze h).eventually (gt_mem_nhds hb)).exists
  filter_upwards [((pressure_limit (boost h t)).sub_const t).eventually
    (gt_mem_nhds ht)] with n hn
  exact (frozen_le n h t).trans_lt hn

end
end IceEntropy.PairGraph
