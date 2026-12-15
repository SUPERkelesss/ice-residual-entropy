module

public import IceEntropy.LagExpense

/-! Only the first block lacks an incoming component. All later rows charge the second component to its original row, once, at the correct sign. -/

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

def Cheap (r ε : ℝ) :=
  ∀ s : Bool, ∀ b b' x : ℝ, |b| ≤ 1/2 → |b'| ≤ 1/2 → |x| ≤ 1/2 →
    |b'-b| ≤ 2*r → toll s b' x ≤ toll s b x + ε

def Cycles (s : ℕ) (τ : ℕ → Bool) := ∀ k, τ (k+s) = !τ k

theorem Cycles.opposite (h : Cycles s τ) : Cycles s (other τ) := by
  intro k
  rw [other,h]
  rfl

namespace Ready
variable (a : Ready T r c A) (h : s*c ≤ r) (b : Cheap r ε)
include a h b

theorem left_cost (σ : ℕ → Bool) :
    subtotal (delay s A).b (delay s A).a σ T ≤ subtotal A.b A.a σ T + T*ε := by
  have e (k : ℕ) (hk : k ∈ range T) :
      portion (delay s A).b (delay s A).a σ k ≤ portion A.b A.a σ k + ε := by
    have z := mem_range.mp hk
    unfold portion
    rw [← Fintype.expect_const (ι := ZMod N) ε,← expect_add_distrib]
    exact expect_le_expect fun x _ => b _ _ _ _ (a.bound _ z x) ((a.good h).bound _ z x)
      (a.left _ z x) ((a.near h z x).trans (by linarith only [a.radius]))
  exact (sum_le_sum e).trans_eq (by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]; rfl)

theorem right_cost (y : Cycles s τ) (p : 0 ≤ ε) :
    subtotal (delay s A).b (delay s A).v (other τ) T ≤
      subtotal A.b A.v τ T + T*ε + s*bulkP 0 := by
  let f := portion A.b A.v τ
  have e (k : ℕ) (hk : k ∈ range T) :
      portion (delay s A).b (delay s A).v (other τ) k ≤
        lag s f k + ε + if k < s then bulkP 0 else 0 := by
    have z := mem_range.mp hk
    by_cases l : s ≤ k
    · rw [ite_eq_right (not_lt.mpr l),add_zero,lag,ite_eq_left l]
      have eq : other τ k = τ (k-s) := by
        have w := y (k-s)
        rw [Nat.sub_add_cancel l] at w
        simp [other,w]
      unfold f portion
      rw [← Fintype.expect_const (ι := ZMod N) ε,← expect_add_distrib,eq]
      refine expect_le_expect fun x _ => ?_
      have d : (delay s A).v k x = A.v (k-s) x := ite_eq_left l
      rw [d]
      exact b _ _ _ _ (a.bound (k-s+1) (by omega) _) ((a.good h).bound _ z _)
        (a.right _ (by omega) _) (a.prior h z l _)
    rw [ite_eq_left (lt_of_not_ge l),lag,ite_eq_right l,zero_add]
    exact (expect_le univ_nonempty fun x _ => (bounds _ ((a.good h).bound _ z x)
      ((a.good h).right _ z x)).2).trans (le_add_of_nonneg_left p)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib,sum_add_distrib,lag_sum,sum_const,card_range,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul]
  refine add_le_add (add_le_add ?_ le_rfl) (mul_le_mul_of_nonneg_right ?_ bulk_nonneg)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le T s)) fun k hk _ =>
      expect_nonneg fun x _ => (bounds (τ k) (a.bound _ (mem_range.mp hk) x)
        (a.right _ (mem_range.mp hk) x)).1
  apply Nat.cast_le.mpr
  exact (card_le_card (t := range s) (fun _ a => mem_range.mpr (mem_filter.mp a).2)).trans_eq
    (card_range s)

theorem transport (y : Cycles s τ) (p : 0 ≤ ε) (σ : ℕ → Bool) :
    payment (delay s A) σ (other τ) T ≤ payment A σ τ T + T*ε + s*bulkP 0 := by
  unfold payment
  linarith only [a.left_cost h b σ,a.right_cost h b y p,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s) bulk_nonneg]

end Ready

end
end IceEntropy.Lag
