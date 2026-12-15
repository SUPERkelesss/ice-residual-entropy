module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Selected inequalities from paper/pauling-upper-bound.md. The integral
and matrix reductions, including the origin of the prefix inequalities,
are proved in the accompanying manuscript. -/

public section
namespace IceEntropy.PaulingUpper

/-- Scalar inequality used to majorize the matrix logarithm. -/
theorem spectral_log (x : ℝ) (h₁ : -1 < x) (h₂ : x < 1) :
    -Real.log (1-x) ≤ x + x^2 + x^2 * (-Real.log (1-x)) := by
  have hx : 0 < 1-x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h (le_of_lt hx)
  rw [mul_sub, mul_inv_cancel₀ hx.ne'] at h'
  have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+x by linarith)
  linarith

/-- The first-contact derivative in the circle integral estimate. -/
theorem positive_crossing (u : ℝ) (h : 0 < u) (hu : u < 1) :
    0 < (1 + (2-u)/u^2) * (u^2/(1+u)) - 1 := by
  have e : (1 + (2-u)/u^2) * (u^2/(1+u)) - 1 = (1-u)^2/(1+u) := by
    field_simp
    ring
  rw [e]
  exact div_pos (pow_pos (sub_pos.mpr hu) 2) (by linarith)

/-- Jensen for a finite spectral measure, via the supporting tangent.
This is applied to each vector in an eigenbasis of a compression. -/
theorem compression_vector {ι : Type*} (S : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hx : ∀ i ∈ S, 0 < x i)
    (norm : ∑ i ∈ S, p i = 1) (y : ℝ) (hy : 0 < y)
    (mean : ∑ i ∈ S, p i * x i = y) :
    -Real.log y ≤ ∑ i ∈ S, p i * (-Real.log (x i)) := by
  have h : ∀ i ∈ S, p i * Real.log (x i) ≤
      p i * Real.log y + (p i * x i)/y - p i := by
    intro i hi
    have ht := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hy)
    rw [Real.log_div (hx i hi).ne' hy.ne'] at ht
    have hw := mul_le_mul_of_nonneg_left ht (hp i hi)
    rw [mul_sub, mul_sub, ← mul_div_assoc, mul_one] at hw
    linarith
  have ht := Finset.sum_le_sum h
  simp only [div_eq_mul_inv] at ht
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, norm, mean, mul_inv_cancel₀ hy.ne', one_mul] at ht
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- The weighted estimate follows from every leading principal minor,
provided the elimination order makes the weights nonincreasing. -/
theorem weighted_prefix (l t w : ℕ → ℝ) (hw : Antitone w)
    (hn : ∀ i, 0 ≤ w i)
    (pref : ∀ k, (∑ i ∈ Finset.range k, l i) ≤ ∑ i ∈ Finset.range k, t i)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, w i * l i) ≤ ∑ i ∈ Finset.range n, w i * t i := by
  have aux : ∀ k : ℕ, w k * ((∑ i ∈ Finset.range k, t i) -
      ∑ i ∈ Finset.range k, l i) ≤
      (∑ i ∈ Finset.range k, w i * t i) - ∑ i ∈ Finset.range k, w i * l i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have a := mul_le_mul_of_nonneg_right (hw (Nat.le_succ k))
        (sub_nonneg.mpr (pref (k+1)))
      simp only [Finset.sum_range_succ] at a ⊢
      linarith
  exact sub_nonneg.mp ((mul_nonneg (hn n) (sub_nonneg.mpr (pref n))).trans (aux n))

/-- Endpoint comparison with reciprocals x=1/s, y=1/t and logarithms
u=log s, v=log t. On positive even degrees one has v*y ≤ u*x. -/
theorem edge_log (x y u v : ℝ) (h : y ≤ x) (k : v*y ≤ u*x) :
    (u+v)*x*y ≤ u*x^2 + v*y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem edge_ratio (x y u v : ℝ) (hx : 0 ≤ x) (hu : 0 < u)
    (huv : u ≤ v) (k : v*y ≤ u*x) :
    (v/u + u/v)*x*y ≤ x^2+y^2 := by
  have hv : 0 < v := hu.trans_le huv
  have h : 0 ≤ v*x-u*y := by
    have hy : y ≤ x :=
      (mul_le_mul_iff_right₀ hv).mp (k.trans (mul_le_mul_of_nonneg_right huv hx))
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hy hu.le).trans
      (mul_le_mul_of_nonneg_right huv hx))
  field_simp
  nlinarith [mul_nonneg h (sub_nonneg.mpr k)]

/-- Combining the bounds on the two weighted sums, using log 2 ≥ 2/3. -/
theorem finish_bound (D L A Q E : ℝ) (hd : 0 ≤ D)
    (ha : A ≤ 2*L + 5/4*D)
    (hq : Q ≤ (2 + 15/8)*D)
    (he : E ≤ 5/8*D + 1/2*A + 3*(D+Q)) :
    E ≤ L + 16*D := by
  linarith

end IceEntropy.PaulingUpper
