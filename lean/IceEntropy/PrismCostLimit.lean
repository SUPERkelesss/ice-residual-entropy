module

public import IceEntropy.PrismRepeat

/-! The total lateral loss vanishes at fixed height and period.
The volume error from the individual tiles is retained explicitly. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology
open PairGraph (bulkP)
noncomputable section

def overhead (m P H : ℕ) (G ε : ℝ) :=
  (2*loss m P H G + 2*volume H (side m*P)*ε + 1) / count m

theorem overhead_limit (P H : ℕ) (G ε : ℝ) :
    Tendsto (fun m => overhead m P H G ε) atTop (𝓝 (2*volume H P*ε)) := by
  let u (t : ℝ) := 2*((1+2*t)^2-1)*P*P*(G+H*bulkP 0) +
    2*volume H P*ε*(1+2*t)^2 + t^4
  have e : u 0 = 2*volume H P*ε := by simp [u]
  have c : Continuous u := by unfold u; fun_prop
  rw [← e]
  refine ((c.tendsto 0).comp (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have q := card_le_card (inter_sub m P)
  change u (1/m) = _
  rw [overhead,loss,discarded,card_sdiff_of_subset (inter_sub m P),Nat.cast_sub q,
    interior,card_core,card_square]
  unfold u volume side span count
  push_cast
  field_simp
  ring

theorem pass_cost {m H P : ℕ} {G ε x y : ℝ} (hm : 0 < m)
    (h : count m*x - loss m P H G ≤ count m*y + loss m P H G +
      2 * volume H (side m*P)*ε + 1) :
    x ≤ y + overhead m P H G ε := by
  rw [overhead,← sub_le_iff_le_add',le_div_iff₀ (count_pos hm)]
  linarith only [h]

end
end IceEntropy.Prism
