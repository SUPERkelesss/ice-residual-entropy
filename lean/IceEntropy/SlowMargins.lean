module

public import IceEntropy.SlowStrip

/-! Averaging excludes neighborhoods of both jumps and strips with excessive variation at the same time. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology Localize
open scoped BigOperators
noncomputable section

variable {L N i m k l p j : ℕ} [NeZero L] [NeZero N] {b : ZMod L → ℝ} {v : Space L N → ℝ}
  {κ ι δ a c g B : ℝ}

theorem no_wrap {y : ZMod L} (h : i ≤ (y+i).val) : y.val+i = (y+i).val := by
  have l : (y+i).val-i < L := (Nat.sub_le _ _).trans_lt (ZMod.val_lt _)
  have e : (((y+i).val-i:ℕ) : ZMod L) = y := by
    rw [Nat.cast_sub h,ZMod.natCast_zmod_val,add_sub_cancel_right]
  exact (congrArg (· + i) ((congrArg ZMod.val e).symm.trans
    (ZMod.val_natCast_of_lt l))).trans (Nat.sub_add_cancel h)

theorem strip_clear {z : ZMod L} (t : clear (L/2) (k+m+l) z) {y : ZMod (L*N)}
    (h : ∃ i < k*N, strip N (z.val+k) m (y+(i:ZMod (L*N))) ≠ 0) :
    clear (edge L N) (1+l*N) y := by
  obtain ⟨i,hi,b⟩ := h
  obtain ⟨v,w⟩ := strip_interval b
  rw [Nat.add_mul] at v
  rw [Nat.add_mul,Nat.add_mul] at w
  have x := no_wrap (show i ≤ (y+i).val by omega)
  have endpt : y.val+(1+l*N) ≤ (z.val+(k+m+l))*N := by
    simp only [Nat.add_mul]
    omega
  refine ⟨endpt.trans_lt (Nat.mul_lt_mul_of_pos_right t.1 (NeZero.pos N)),?_⟩
  rcases t.2 with left|right
  · exact Or.inl (endpt.trans_lt (Nat.mul_lt_mul_of_pos_right left (NeZero.pos N)))
  exact Or.inr ((Nat.mul_le_mul_right N right).trans (by omega))

theorem strip_affine {z : ZMod L} (t : clear (L/2) (k+m+l) z) (hl : 0 < l) (c g : ℝ) :
    Neighborhood (k*N) (strip N (z.val+k) m) (signal L N l c g) (g/N) := by
  intro y hy
  rw [signal_step hl (strip_clear t hy),sub_sub_cancel]

theorem find_strip (hk : 0 < κ) (hi : 0 < ι) (ha : 0 < a)
    (hm : 0 < m) (ml : m ≤ L) (bp : (m:ℝ)/L ≤ κ^2)
    (r : Vary b κ) (s : a ≤ massInside b)
    (f : 2*(↑(k+m+l)/(L:ℝ)) + 20*κ/ι < a/2) :
    ∃ z : ZMod L, clear (L/2) (k+m+l) z ∧
      a/2 ≤ depth (b (z+k)) ∧ oscillation m b (z+k) ≤ ι := by
  by_contra! bad
  let n := k+m+l
  have t (z : ZMod L) : depth (b (z+k)) ≤
      a/2+(hit L n z + hit (L/2) n z)+oscillation m b (z+k)/ι := by
    have h := hit_nonneg L n z
    have y := hit_nonneg (L/2) n z
    have v := div_nonneg (oscillation_nonneg m b (z+k)) hi.le
    by_cases clean : clear (L/2) n z
    · by_cases u : a/2 ≤ depth (b (z+k))
      · have w : 1 < oscillation m b (z+k)/ι := (one_lt_div hi).mpr (bad z clean u)
        linarith only [ha,h,y,w,depth_le (b (z+k))]
      linarith only [u,v,h,y]
    linarith only [ha,v,unclean clean,depth_le (b (z+k))]
  have y := expect_le_expect (s := univ) fun z _ => t z
  rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,Fintype.expect_const,← expect_div,
    slide_mean (k:ZMod L) (oscillation m b),slide_mean (k:ZMod L) (fun z => depth (b z))] at y
  have v := div_le_div_of_nonneg_right (r.variation hm ml hk le_rfl bp) hi.le
  unfold massInside at s
  change 2*((n:ℝ)/L)+20*κ/ι < a/2 at f
  linarith only [y,s,hit_mean (M := L) L n,hit_mean (M := L) (L/2) n,v,f]

end
end IceEntropy.Slow
