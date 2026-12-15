module

public import IceEntropy.CutKernel
public import IceEntropy.FourierSheet
import Mathlib.Tactic.Ring

/-!
An open arrow moment is a single off-diagonal entry sum in the colour
basis. Both faces of the cut stay in the same finite graph. In particular
there is no assumption of independence or uniqueness in infinite volume.
-/

@[expose] public section
namespace IceEntropy.CutTransfer
open Layers LayerToggles CutKernel FourierSheet Finset Matrix
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

abbrev Mat (Q : Type*) := Matrix (Mask Q) (Mask Q) ℝ

def openSum (Y : Mat Q) (T : Finset Q) (f : Mask Q → Mask Q → ℝ) : ℝ :=
  ∑ x, ∑ y, if ∀ p ∉ T, x p = y p then Y x y * f x y else 0

def mass (Y : Mat Q) (T : Finset Q) := openSum Y T (fun _ _ => 1)

def obs (S : Finset Q) (s : Bool) (x y : Mask Q) := CutKernel.sign S (if s then x else y)

def mom (Y : Mat Q) (T S : Finset Q) (s : Bool) := openSum Y T (obs S s)

def diff (Y : Mat Q) (T S : Finset Q) := (mom Y T S true - mom Y T S false) / mass Y T

def cf (X : Mat Q) (T S : Finset Q) (s : Bool) : ℝ :=
  ∑ u, if ∀ p ∈ T, u p = false then
    (if s then X (change (mask S) u) u else X u (change (mask S) u)) else 0

variable {X Y : Mat Q} {c : ℂ} {S T : Finset Q}

theorem mass_bound (hy : ∀ x y, 0 ≤ Y x y) (T : Finset Q) :
    Y.trace ≤ mass Y T := by
  unfold mass openSum Matrix.trace
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun y =>
    if ∀ p ∉ T, x p = y p then Y x y * 1 else 0) (fun y _ => ?_) (mem_univ x))
  · simp
  · split
    · simpa using hy x y
    · exact le_rfl

theorem entries (h : Rel X Y c) (u v : Mask Q) :
    (X u v : ℂ) =
      c * ∑ x, ∑ y, (Y x y : ℂ) * (B true u x * B false v y) := by
  have h₁ : (X u v : ℂ) = _ :=
    congrArg (fun M : Matrix (Mask Q) (Mask Q) ℂ => M u v) h
  rw [h₁]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change B true u x * (Y x y : ℂ) * B false v y = _
  ring

private def pair (S : Finset Q) (s : Bool) (u x y : Mask Q) :=
  if s then B true (change (mask S) u) x * B false u y
  else B true u x * B false (change (mask S) u) y

def unitPhase (s : Bool) (k : ℕ) := (if s then Complex.I else -Complex.I)^k

private theorem pair_sum (hst : S ⊆ T) (s : Bool) (x y : Mask Q) :
    (∑ u, if ∀ p ∈ T, u p = false then pair S s u x y else 0) =
      if ∀ p ∉ T, x p = y p then
        (2:ℂ)^(Fintype.card Q - T.card) * unitPhase s S.card * obs S s x y else 0 := by
  cases s
  · have e : (∀ p ∉ T, y p = x p) ↔ (∀ p ∉ T, x p = y p) :=
      ⟨fun h p hp => (h p hp).symm,fun h p hp => (h p hp).symm⟩
    have h := CutKernel.pinned hst false y x
    rw [if_congr e rfl rfl] at h
    simpa only [pair,obs,unitPhase,Bool.false_eq_true,ite_false,Bool.not_false,
      mul_comm (B true _ _) (B false _ _)] using h
  · exact CutKernel.pinned hst true x y

theorem convert_sum (h : Rel X Y c) (hst : S ⊆ T) (s : Bool) :
    (cf X T S s : ℂ) = c * (2:ℂ)^(Fintype.card Q - T.card) * unitPhase s S.card *
        (mom Y T S s : ℂ) := by
  have term (u : Mask Q) :
      ((if ∀ p ∈ T, u p = false then
        (if s then X (change (mask S) u) u else X u (change (mask S) u)) else 0 : ℝ) : ℂ) =
      c * ∑ x, ∑ y, (Y x y : ℂ) *
        (if ∀ p ∈ T, u p = false then pair S s u x y else 0) := by
    by_cases hu : ∀ p ∈ T, u p = false
    · simp only [ite_eq_left hu]
      cases s
      · exact entries h u (change (mask S) u)
      · exact entries h (change (mask S) u) u
    · simp [ite_eq_right hu]
  unfold cf mom openSum
  rw [Complex.ofReal_sum]
  simp_rw [term,← mul_sum]
  rw [sum_comm]
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,← mul_sum]
  simp only [← mul_sum]
  simp_rw [pair_sum hst]
  simp only [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp only [Complex.ofReal_mul,Complex.ofReal_zero] <;> ring

theorem closed (h : Rel X Y c) :
    (X.trace : ℂ) = c * (2:ℂ)^Fintype.card Q * Y.trace := by
  have m : mom Y ∅ ∅ true = Y.trace := by
    simp [mom,openSum,obs,CutKernel.sign,Matrix.trace,← funext_iff]
  have q : cf X ∅ ∅ true = X.trace := by
    have h0 (u : Mask Q) : change (mask ∅) u = u := by funext i; simp [change,mask]
    simp [cf,h0,Matrix.trace]
  simpa only [q,m,card_empty, tsub_zero,unitPhase,pow_zero,mul_one] using
    convert_sum h (Subset.refl (∅ : Finset Q)) true


def cosine (k : ℕ) := (Complex.I ^ k).re

theorem cosine_bound (k : ℕ) : |cosine k| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (by simp)

theorem phase_re (s : Bool) (k : ℕ) : (unitPhase s k).re = cosine k := by
  cases s
  · change ((-Complex.I)^k).re = (Complex.I ^ k).re
    rw [← Complex.conj_I, ← map_pow, Complex.conj_re]
  · rfl

theorem phase_cancel (s : Bool) (k : ℕ) : unitPhase (!s) k * unitPhase s k = 1 := by
  unfold unitPhase
  rw [← mul_pow]
  cases s <;> simp [Complex.I_mul_I]

theorem cross_identity (h : Rel X Y c) (hst : S ⊆ T) (s : Bool) :
    mom Y T S s * X.trace = cosine S.card * cf X T S s * 2^T.card * Y.trace := by
  have hp : (mom Y T S s : ℂ) * X.trace =
      unitPhase (!s) S.card * cf X T S s * 2^T.card * Y.trace := by
    rw [closed h, convert_sum h hst s]
    have poweq : (2:ℂ)^(Fintype.card Q - T.card) * 2^T.card = 2^Fintype.card Q :=
      by rw [← pow_add, Nat.sub_add_cancel (card_le_univ _)]
    calc
      _ = (mom Y T S s : ℂ) * (c *
          (2^(Fintype.card Q - T.card) * 2^T.card) * Y.trace)
          * (unitPhase (!s) S.card * unitPhase s S.card) := by
        rw [phase_cancel,poweq,mul_one]
      _ = _ := by ring
  have he := congrArg Complex.re hp
  rw [Complex.re_mul_ofReal,Complex.ofReal_re,Complex.re_mul_ofReal,
    ← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,Complex.re_mul_ofReal,
    Complex.re_mul_ofReal,phase_re] at he
  exact he

theorem trace_pos (h : Rel X Y c) (hx : 0 < X.trace) (hy : ∀ x y, 0 ≤ Y x y) :
    0 < Y.trace := by
  have hn : 0 ≤ Y.trace := sum_nonneg fun i _ => hy i i
  exact hn.lt_of_ne (by
    intro e
    have H := closed h
    rw [← e,Complex.ofReal_zero,mul_zero] at H
    exact hx.ne' (Complex.ofReal_eq_zero.mp H))

theorem bound (h : Rel X Y c) (hx : 0 < X.trace) (hy : ∀ x y, 0 ≤ Y x y)
    (hst : S ⊆ T) :
    |diff Y T S| * X.trace ≤ 2^T.card * |cf X T S true - cf X T S false| := by
  have hz := trace_pos h hx hy
  have hm := hz.trans_le (mass_bound hy T)
  have e : (mom Y T S true - mom Y T S false) * X.trace =
      cosine S.card * (cf X T S true - cf X T S false) * 2^T.card * Y.trace := by
    rw [sub_mul,cross_identity h hst,cross_identity h hst]
    ring
  rw [diff,abs_div,abs_of_pos hm,div_mul_eq_mul_div,
    ← abs_of_pos hx,← abs_mul,e,abs_mul,abs_mul,abs_mul,abs_of_pos hz,
    abs_of_pos (by positivity : 0 < (2:ℝ)^T.card)]
  apply (div_le_iff₀ hm).mpr
  conv_rhs => rw [mul_comm (2 ^ T.card)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (cosine_bound _)) (by positivity))
    (mass_bound hy T) hz.le (by positivity)

end
end IceEntropy.CutTransfer
