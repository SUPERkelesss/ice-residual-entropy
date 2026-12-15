module

public import IceEntropy.LagSplit

/-! Store half of one signed component for a block of layers. Compensate its divergence by a sliding sum so the physical bottom current is unchanged. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
noncomputable section

variable {N T k m s i : ℕ} [NeZero N] {σ τ : ℕ → Bool}
  {A : Split N} {V : Flow (ZMod N)} {r ε c : ℝ} {R : ℝ → ℝ → ℝ} {F M U : P → ℝ}

def lag (s : ℕ) (f : ℕ → ℝ) (k : ℕ) := if s ≤ k then f (k-s) else 0

def buffer (s : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  (∑ i ∈ range k, f i) - ∑ i ∈ range (k-s), f i

theorem lag_step (s : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (k+1-s), f i) = (∑ i ∈ range (k-s), f i) + lag s f k := by
  rw [lag]
  split
  · rw [show k+1-s=k-s+1 by omega,sum_range_succ]
  rw [show k+1-s=0 by omega,show k-s=0 by omega,add_zero]

theorem lag_sum (s : ℕ) (f : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ range T, lag s f k = ∑ k ∈ range (T-s), f k := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ,ih,lag_step s f T]

theorem buffer_step (s : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    buffer s f (k+1) = buffer s f k + f k - lag s f k := by
  rw [buffer,buffer,sum_range_succ,lag_step]
  ring

theorem buffer_bound {f : ℕ → ℝ} (e : 0 ≤ ε) (p : ∀ i < k, |f i| ≤ ε) (s : ℕ) :
    |buffer s f k| ≤ s*ε := by
  let a := k-s
  have h : k = a+(k-a) := by unfold a; omega
  have l : k-a ≤ s := by unfold a; omega
  have u : (∑ i ∈ range k, f i) =
      (∑ i ∈ range a, f i) + ∑ i ∈ range (k-a), f (a+i) :=
    (congrArg (fun n => ∑ i ∈ range n, f i) h).trans (sum_range_add _ _ _)
  rw [buffer,u,show k-s=a from rfl,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i hi => p (a+i) (by have := mem_range.mp hi; omega))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) e

def delay (s : ℕ) (A : Split N) : Split N where
  b k p := A.b k p + buffer s (fun i => diff 1 (A.v i) p) k / 2
  a := A.a
  v k p := lag s (fun i => A.v i p) k

omit [NeZero N] in
theorem delay_bottom (s : ℕ) (A : Split N) : (delay s A).b 0 = A.b 0 := by
  funext x
  simp [delay,buffer]

theorem delay_div (g : Good T A) (s : ℕ) (h : k < T) (p : ZMod N) :
    (delay s A).b k p = (delay s A).b (k+1) p + diff 1 (mid (delay s A) k) p := by
  have w := g.div k h p
  simp only [delay,buffer_step,mid,diff,lag] at w ⊢
  split <;> linarith only [w]

end
end IceEntropy.Lag
