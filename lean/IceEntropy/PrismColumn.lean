module

public import IceEntropy.PrismFold

/-! Passing from a square to its interior periods. The lateral loss
depends on the area of the discarded columns and their height. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

def line (H : ℕ) (g : Raw → ℝ) (A : Rows) (f : ℕ → Raw → ℝ) (p : Raw) :=
  g p * bottom A p - ∑ k ∈ range H, f k p

def score (H W : ℕ) (g : Raw → ℝ) (A : Rows) (f : ℕ → Raw → ℝ) :=
  reward W g A - total H W f

def interior (m P : ℕ) := core P m (m*m)
def discarded (m P : ℕ) := square (side m*P) \ interior m P
def loss (m P H : ℕ) (G : ℝ) := ((discarded m P).card : ℝ)*(G+H*bulkP 0)
def count (m : ℕ) := ((↑(m*m) : ℝ)*↑(m*m))

variable {m H P T R d : ℕ} {A : Rows} {B : ℕ → Raw → Tilt} {σ : ℕ → Bool}
  {g : Raw → ℝ} {f : ℕ → Raw → ℝ} {G : ℝ}

theorem inter_sub (m P : ℕ) : interior m P ⊆ square (side m*P) := core_sub _ _ _

theorem count_pos (hm : 0 < m) : 0 < count m := by unfold count; positivity

theorem score_line (H W : ℕ) (g : Raw → ℝ) (A : Rows) (f : ℕ → Raw → ℝ) :
    score H W g A f = ∑ p ∈ square W, line H g A f p := by
  rw [score,total,sum_comm, reward,← sum_sub_distrib]
  rfl

theorem outside_bound (hh : 0 < H) (hg : ∀ p, |g p| ≤ G)
    (ok : Valid σ H (side m*P) A)
    (c : ∀ k < H, ∀ p ∈ discarded m P, 0 ≤ f k p ∧ f k p ≤ bulkP 0) :
    |score H (side m*P) g A f - ∑ p ∈ interior m P, line H g A f p| ≤ loss m P H G := by
  rw [score_line,← sum_sdiff (inter_sub m P)]
  simp only [add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  change (∑ p ∈ discarded m P, |line H g A f p|) ≤ _
  rw [loss,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((bottom_bound ok hh (mem_sdiff.mp hp).1).trans (by norm_num))).trans (hg p)
  rw [abs_of_nonneg (sum_nonneg fun k hk => (c k (mem_range.mp hk) p hp).1)]
  refine (sum_le_sum fun k hk => (c k (mem_range.mp hk) p hp).2).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

theorem cycle_line (hg : Cycle P g) (ha : Cycle P (A 0)) (hf : ∀ k < H, Cycle P (f k)) :
    Cycle P (line H g A f) := by
  intro v p
  rw [line,line,hg v p,bottom,ha v p]
  exact congrArg (_ - ·) (sum_congr rfl fun k hk => hf k (mem_range.mp hk) v p)

theorem upper_core (hm : 0 < m) (hg : Cycle P g)
    (c : ∀ k < H, ∀ p ∈ square (side m*P), B k p ∈ domain) :
    (∑ p ∈ interior m P, line H g A (penalty B) p) ≤
      count m * score H P g (foldRows P m A) (penalty (foldMeans P m B)) := by
  rw [interior,core_sum,sum_comm,score_line,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have e : count m = ((belt m).card : ℝ) := by rw [belt,card_band,Nat.cast_mul,count]
  rw [e,← card_mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [line,bottom,hg _ _,foldRows,expect_apply,expect_sub_distrib,
    expect_const (belt_ne hm),expect_sum_comm,← mul_expect]
  refine sub_le_sub_left (sum_le_sum fun k hk => ?_) _
  apply jensen (belt_ne hm)
  exact fun v hv => c k (mem_range.mp hk) _
    (inter_sub m P (mem_core.mpr ⟨v,hv,p,hp,rfl⟩))

theorem upper_square (hh : 0 < H) (hm : 0 < m) (hg : Cycle P g)
    (bg : ∀ p, |g p| ≤ G) (ok : Valid σ H (side m*P) A)
    (c : ∀ k < H, ∀ p ∈ square (side m*P), B k p ∈ domain) :
    score H (side m*P) g A (penalty B) ≤
      count m * score H P g (foldRows P m A) (penalty (foldMeans P m B)) + loss m P H G := by
  have t := outside_bound (f := penalty B) hh bg ok fun k hk p hp =>
    charge_bounds (c k hk p (mem_sdiff.mp hp).1)
  exact (sub_le_iff_le_add'.mp (abs_le.mp t).2).trans
    (add_le_add_left (upper_core hm hg c) _)

theorem lower_square {τ : ℕ → Bool} {X : Rows} {y : ℕ → Raw → ℝ}
    (hh : 0 < H) (hg : Cycle P g) (bg : ∀ p, |g p| ≤ G)
    (ha : Cycle P (A 0)) (hf : ∀ k < H, Cycle P (f k))
    (ok : Valid τ H (side m*P) X)
    (agree : ∀ p ∈ interior m P, X 0 p = A 0 p)
    (price : ∀ p ∈ interior m P, ∀ k < H, y k p = f k p)
    (rim : ∀ p ∈ discarded m P, ∀ k < H, y k p = bulkP 0) :
    count m * score H P g A f - loss m P H G ≤ score H (side m*P) g X y := by
  have t := outside_bound (f := y) hh bg ok fun k hk p hp => by
    rw [rim p hp k hk]; exact ⟨bulk_nonneg,le_rfl⟩
  have e : (∑ p ∈ interior m P, line H g X y p) = count m * score H P g A f := by
    rw [score_line,count,← (cycle_line hg ha hf).sum m (m*m)]
    refine sum_congr rfl fun p hp => ?_
    rw [line,line,bottom,bottom,agree p hp]
    exact congrArg (_ - ·) (sum_congr rfl fun k hk => price p hp k (mem_range.mp hk))
  rw [e] at t
  linarith only [(abs_le.mp t).1]

end
end IceEntropy.Prism
