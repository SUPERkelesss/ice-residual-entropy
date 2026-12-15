module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Walsh inversion on a finite Boolean face, with a global reversal symmetry. -/

public section

namespace IceEntropy.FaceMoments

open Finset

noncomputable section

variable {ι : Type*}

def spin (b : Bool) : ℝ := if b then 1 else -1

def walsh (A : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ A, spin (x i)

def flip (x : ι → Bool) : ι → Bool := fun i => !(x i)

def FlipInvariant (p : (ι → Bool) → ℝ) : Prop := ∀ x, p (flip x) = p x

variable [Fintype ι] [DecidableEq ι]

def moment (p : (ι → Bool) → ℝ) (A : Finset ι) : ℝ :=
  ∑ x, p x * walsh A x

omit [DecidableEq ι] in
private theorem kernel (x y : ι → Bool) :
    (∑ A ∈ (univ : Finset ι).powerset, walsh A x * walsh A y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp only [walsh, ← prod_mul_distrib, ← prod_one_add]
  split
  · subst y
    have h (i : ι) : 1 + spin (x i) * spin (x i) = 2 := by
      cases e : x i <;> norm_num [spin]
    simp_rw [h, prod_const, card_univ]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases e : x i <;> cases d : y i <;> simp [e, d] at hi <;> norm_num [spin]

/-- Unnormalized inversion works for arbitrary real masses. -/
theorem inversion (p : (ι → Bool) → ℝ) (x : ι → Bool) :
    (∑ A ∈ (univ : Finset ι).powerset, moment p A * walsh A x) =
      p x * 2 ^ Fintype.card ι := by
  simp only [moment, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, kernel]
  simp [mul_ite]

variable {p q : (ι → Bool) → ℝ}

theorem eq_of_moments (h : ∀ A, moment p A = moment q A) : p = q := by
  funext x
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card ι) (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [← inversion, ← inversion]
  simp_rw [h]

theorem odd_moment_zero (hp : FlipInvariant p) {A : Finset ι} (hA : Odd A.card) :
    moment p A = 0 := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨flip, flip, fun x => by funext i; simp [flip], fun x => by funext i; simp [flip]⟩
  have hs (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]
  have hw (x : ι → Bool) : walsh A (flip x) = -walsh A x := by
    simp only [walsh, flip, hs, ← neg_one_mul (spin _)]
    rw [prod_mul_distrib, prod_const, hA.neg_one_pow, neg_one_mul]
  have he : moment p A = -moment p A := by
    unfold moment
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change p x * walsh A x = -(p (flip x) * walsh A (flip x))
    rw [hp x, hw, mul_neg, neg_neg]
  linarith

theorem eq_of_even_moments (hp : FlipInvariant p) (hq : FlipInvariant q)
    (h : ∀ A : Finset ι, Even A.card → moment p A = moment q A) : p = q := by
  apply eq_of_moments
  intro A
  rcases Nat.even_or_odd A.card with he | ho
  · exact h A he
  · rw [odd_moment_zero hp ho, odd_moment_zero hq ho]

theorem exists_nonempty_even (hp : FlipInvariant p) (hq : FlipInvariant q)
    (hm : ∑ x, p x = ∑ x, q x) (hne : p ≠ q) :
    ∃ A : Finset ι, A.Nonempty ∧ Even A.card ∧ moment p A ≠ moment q A := by
  by_contra h
  apply hne
  apply eq_of_even_moments hp hq
  intro A he
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simpa [moment, walsh] using hm
  · exact by_contra fun hn => h ⟨A, ha, he, hn⟩

end
end IceEntropy.FaceMoments
