module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.NoncommRing

/-! Absorption of the six-site corner difference. The graph construction
and the small integer input identities are checked separately. -/

public section
namespace IceEntropy.SlabCorner

variable {R : Type*} [Ring R] (p q : R)

def tail : List Bool → R
  | [] => 1
  | b :: t => (if b then p else q) * tail t

theorem survives (hp : (p*q-q*p)*p = p*q-q*p)
    (hq : (p*q-q*p)*q = p*q-q*p) (w : List Bool) :
    p*q*tail p q w - q*p*tail p q w = p*q-q*p := by
  rw [← sub_mul]
  induction w with
  | nil => simp [tail]
  | cons b t ih =>
    cases b <;> simp only [tail, ↓reduceIte, Bool.false_eq_true, ← mul_assoc, hp, hq] <;>
      exact ih

theorem repeated (a b : R) (ha : a*(a-b) = a-b) (hb : (a-b)*b = a-b)
    (m : ℕ) : a^m - b^m = m • (a-b) := by
  have fixed (n : ℕ) : a^n*(a-b) = a-b := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, ha, ih]
  have right (n : ℕ) : (n • (a-b))*b = n • (a-b) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, add_mul, ih, hb]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, show a^m*a - b^m*b =
      a^m*(a-b) + (a^m-b^m)*b by noncomm_ring]
    rw [fixed, ih, right, succ_nsmul, add_comm]

end IceEntropy.SlabCorner
