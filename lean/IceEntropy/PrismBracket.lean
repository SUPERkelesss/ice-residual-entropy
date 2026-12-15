module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Width estimates for the color bracket. GKS, the graph interpretation
and the estimate of the pinning loss are separate mathematical arguments. -/

public section
namespace IceEntropy.PrismBracket

theorem width_antitone (lower upper : ℕ → ℝ)
    (hl : Monotone lower) (hu : Antitone upper) :
    Antitone (fun j => upper j - lower j) :=
  fun _ _ h => sub_le_sub (hu h) (hl h)

/-- Summing an antitone interval width over any consecutive range
pays the initial loss only once, plus a fixed cost per new sheet. -/
theorem telescope (w t : ℕ → ℝ) (cost : ℝ)
    (mono : Antitone w)
    (step : ∀ i, w i = t i - t (i+1) + cost)
    (k m : ℕ) :
    (m : ℝ) * (w (k+m) - cost) ≤ t k - t (k+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hw : w (k + m + 1) ≤ w (k + m) :=
      mono (Nat.le_succ _)
    have aux := mul_le_mul_of_nonneg_left
      (sub_le_sub hw (le_refl cost)) (Nat.cast_nonneg (α := ℝ) m)
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith [step (k+m)]

theorem bound (w t : ℕ → ℝ) (cost : ℝ) (mono : Antitone w)
    (step : ∀ i, w i = t i - t (i+1) + cost)
    (ht : ∀ i, 0 ≤ t i) (k m : ℕ) :
    (m : ℝ) * (w (k+m) - cost) ≤ t k :=
  (telescope w t cost mono step k m).trans (sub_le_self _ (ht _))

end IceEntropy.PrismBracket
