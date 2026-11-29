module

public import Mathlib

public section

namespace IceEntropy.ScreenedPenalty

open Finset

/-- Halving the marked Ih filling makes its odds against the empty filling
equal to the cubic odds. Summing the two fillings costs exactly this factor. -/
theorem screened_pair (empty marked : ℝ) (odds : 32 * marked = empty) :
    64 * (marked / 2) = empty ∧
      65 * (empty + marked) = 66 * (empty + marked / 2) := by
  constructor <;> linarith

/-- Exact change in a finite partition sum on penalizing one event. -/
theorem halve_event {α : Type*} [Fintype α] (w : α → ℝ)
    (event : α → Prop) [DecidablePred event] :
    (∑ x, (if event x then w x / 2 else w x)) =
      (∑ x, w x) - (∑ x, (if event x then w x else 0)) / 2 := by
  have pointwise (x : α) :
      (if event x then w x / 2 else w x) =
        w x - (if event x then w x else 0) / 2 := by
    by_cases h : event x
    · simp only [ite_eq_left h]
      ring
    · simp [h]
  simp_rw [pointwise]
  rw [Finset.sum_sub_distrib, Finset.sum_div]

/-- Earlier penalties on disjoint boxes depend only on this box's exterior.
A lower probability bound on every exterior fiber survives these penalties. -/
theorem freq_under_exterior_weight {α : Type*} [Fintype α]
    (total marked penalty : α → ℝ) (p : ℝ)
    (nonneg : ∀ x, 0 ≤ penalty x) (fiber : ∀ x, p * total x ≤ marked x) :
    p * (∑ x, penalty x * total x) ≤ ∑ x, penalty x * marked x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    p * (penalty x * total x) = penalty x * (p * total x) := by ring
    _ ≤ penalty x * marked x := mul_le_mul_of_nonneg_left (fiber x) (nonneg x)

/-- Z i is the partition sum after i halvings; mass i is the unnormalized
mass of the next event under precisely those i previous halvings. -/
theorem penalty_bound (Z mass : ℕ → ℝ) (m : ℕ) (p : ℝ)
    (hq : 0 ≤ 1 - p / 2)
    (step : ∀ i < m, Z (i+1) = Z i - mass i / 2)
    (freq : ∀ i < m, p * Z i ≤ mass i) :
    Z m ≤ (1 - p / 2)^m * Z 0 := by
  have bound : ∀ i ≤ m, Z i ≤ (1 - p / 2)^i * Z 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have him : i < m := hi
      calc
        Z (i+1) = Z i - mass i / 2 := step i him
        _ ≤ (1 - p / 2) * Z i := by linarith [freq i him]
        _ ≤ (1 - p / 2) * ((1 - p / 2)^i * Z 0) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt him)) hq
        _ = (1 - p / 2)^(i+1) * Z 0 := by ring
  exact bound m le_rfl

/-- A comparison with the penalized hexagonal sum leaves the full gain in
the physical partition ratio. A multiplicative boundary cost is allowed. -/
theorem physical_ratio_bound (Z mass : ℕ → ℝ) (m : ℕ) (p cost cubic : ℝ)
    (hq : 0 ≤ 1 - p / 2) (hc : 0 ≤ cost)
    (step : ∀ i < m, Z (i+1) = Z i - mass i / 2)
    (freq : ∀ i < m, p * Z i ≤ mass i)
    (residual : cubic ≤ cost * Z m) :
    cubic ≤ cost * ((1 - p / 2)^m * Z 0) :=
  residual.trans (mul_le_mul_of_nonneg_left (penalty_bound Z mass m p hq step freq) hc)

end IceEntropy.ScreenedPenalty
