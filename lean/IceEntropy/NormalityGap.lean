module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite amplification and arithmetic for the four-layer ice certificate.
The graph interpretation, local enumeration and loop conditioning are external. -/

public section
namespace IceEntropy.NormalityGap
open Finset

/-- Given a lower mass fraction even after earlier penalties, a loss of
size u on each marked event yields an exponential moment bound. -/
theorem thin {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (mark : ℕ → Ω → ℝ)
    (m : ℕ) (u p : ℝ) (hu : 0 ≤ u) (hp : 0 ≤ 1 - u * p)
    (hw : ∑ x, w x = 1)
    (mass : ∀ i < m, p * (∑ x, w x * ∏ j ∈ range i, (1 - u * mark j x)) ≤
        ∑ x, (w x * ∏ j ∈ range i, (1 - u * mark j x)) * mark i x) :
    (∑ x, w x * ∏ j ∈ range m, (1 - u * mark j x)) ≤ (1 - u * p)^m := by
  induction m with
  | zero => simp [hw]
  | succ m ih =>
    let a := fun x => w x * ∏ j ∈ range m, (1 - u * mark j x)
    have hm : p * (∑ x, a x) ≤ ∑ x, a x * mark m x := mass m (Nat.lt_succ_self m)
    have hi : (∑ x, a x) ≤ (1 - u * p)^m :=
      ih (fun i h => mass i (Nat.lt_succ_of_lt h))
    simp_rw [prod_range_succ, ← mul_assoc]
    change (∑ x, a x * (1 - u * mark m x)) ≤ _
    have step (x : Ω) : a x * (1 - u * mark m x) = a x - u * (a x * mark m x) := by ring
    simp_rw [step]
    rw [sum_sub_distrib, ← mul_sum, pow_succ']
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hm hu] :
        (∑ x, a x) - u * (∑ x, a x * mark m x) ≤ (1 - u * p) * ∑ x, a x)
      (mul_le_mul_of_nonneg_left hi hp)

/-- Sum over coarse boundary records. P,Q are normalized squared slab
amplitudes, R the normalized cross term, and D the squared local cosine loss. -/
theorem overlap {ι : Type*} [Fintype ι] (P Q R D : ι → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (hD : ∀ i, 0 ≤ D i)
    (unitQ : ∑ i, Q i = 1) (fiber : ∀ i, R i ^ 2 ≤ D i * P i * Q i) :
    (∑ i, R i)^2 ≤ ∑ i, D i * P i := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun i => D i * P i) (g := Q) (r := R)
    (fun i _ => mul_nonneg (hD i) (hP i)) (fun i _ => hQ i) (fun i _ => fiber i)
  rwa [unitQ, mul_one] at h

/-- The constants include one doubled slab, 96 degree-two vertices,
cycle rank 125 and packing density 1/49. -/
theorem rate :
    (1 - (19840^2 + 31472 * 44104 : ℝ)^2 /
      ((19840^2 + 31472^2) * (19840^2 + 44104^2))) *
    ((19840^2 + 31472^2) / 2^125) / 4^96 / (2 * 49) > 1 / 10^90 := by
  norm_num

end IceEntropy.NormalityGap
