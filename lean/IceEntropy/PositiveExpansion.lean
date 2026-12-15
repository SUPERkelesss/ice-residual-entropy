module

public import IceEntropy.ColorVertex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
The cone of positive sums of binary characters. We only need the
involution law for translations and a neutral element. Marginalizing
any number of hidden labels preserves the cone. The construction also
gives a pinning bound without taking a hard-coupling limit.
-/

@[expose] public section
namespace IceEntropy.PositiveExpansion
open Finset
noncomputable section

class Bits (Ω : Type*) where
  zero : Ω
  op : Ω → Ω → Ω
  left : ∀ x, op zero x = x
  right : ∀ x, op x zero = x
  inv : ∀ x y, op x (op x y) = y

local infixl:65 " ⊞ₓ " => Bits.op

instance : Bits Bool where
  zero := false
  op := Bool.xor
  left := by decide
  right := by decide
  inv := by decide

instance {Ω ι : Type*} [Bits Ω] : Bits (ι → Ω) where
  zero := fun _ => Bits.zero
  op x y := fun p => x p ⊞ₓ y p
  left x := funext fun p => Bits.left (x p)
  right x := funext fun p => Bits.right (x p)
  inv x y := funext fun p => Bits.inv (x p) (y p)

instance {Ω Ξ : Type*} [Bits Ω] [Bits Ξ] : Bits (Ω × Ξ) where
  zero := (Bits.zero,Bits.zero)
  op x y := (x.1 ⊞ₓ y.1,x.2 ⊞ₓ y.2)
  left x := Prod.ext (Bits.left x.1) (Bits.left x.2)
  right x := Prod.ext (Bits.right x.1) (Bits.right x.2)
  inv x y := Prod.ext (Bits.inv x.1 y.1) (Bits.inv x.2 y.2)

variable {Ω Ξ : Type*} [Bits Ω] [Bits Ξ]

def Lin (u : Ω → Ξ) : Prop := ∀ x y, u (x ⊞ₓ y) = (u x ⊞ₓ u y)

inductive Cone : (Ω → ℝ) → Prop where
  | char {f} (hf : ∀ x y, f (x ⊞ₓ y) = f x * f y) : Cone f
  | add {f g} (hf : Cone f) (hg : Cone g) : Cone (fun x => f x + g x)
  | scale {f} (c : ℝ) (hc : 0 ≤ c) (hf : Cone f) : Cone (fun x => c * f x)

namespace Cone

variable {f g : Ω → ℝ}

theorem one : Cone (fun _ : Ω => 1) := .char fun _ _ => (mul_one _).symm

theorem mul (hf : Cone f) (hg : Cone g) : Cone (fun x => f x * g x) := by
  induction hf with
  | char h =>
    induction hg with
    | char k => exact .char fun x y => by rw [h,k]; ring
    | add _ _ hu hv => simp only [mul_add]; exact hu.add hv
    | scale c hc _ hu => simp only [mul_left_comm _ c]; exact hu.scale c hc
  | add _ _ hu hv => simp only [add_mul]; exact hu.add hv
  | scale c hc _ hu => simp only [mul_assoc]; exact hu.scale c hc

theorem prod {ι : Type*} (s : Finset ι) (F : ι → Ω → ℝ)
    (h : ∀ i, Cone (F i)) : Cone (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (Ω := Ω))
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem comp {u : Ξ → Ω} (hf : Cone f) (hu : Lin u) : Cone (fun z => f (u z)) := by
  induction hf with
  | char h => exact .char fun x y => by rw [hu,h]
  | add _ _ hx hy => exact hx.add hy
  | scale c hc _ hx => exact hx.scale c hc

theorem sum_nonneg [Fintype Ω] (hf : Cone f) : 0 ≤ ∑ x, f x := by
  induction hf with
  | @char f h =>
    by_cases hone : ∀ x, f x = 1
    · exact Finset.sum_nonneg fun x _ => by rw [hone x]; exact zero_le_one
    rw [not_forall] at hone
    obtain ⟨z,hz⟩ := hone
    let e : Ω ≃ Ω := ⟨Bits.op z, Bits.op z, Bits.inv z, Bits.inv z⟩
    have eq : f z * ∑ x, f x = 1 * ∑ x, f x := by
      rw [one_mul, mul_sum]
      simp_rw [← h]
      exact e.sum_comp f
    have hz' : ∑ x, f x = 0 := by
      by_contra hne
      exact hz (mul_right_cancel₀ hne eq)
    exact hz'.ge
  | add _ _ hu hv => rw [sum_add_distrib]; exact add_nonneg hu hv
  | scale c hc _ hu => rw [← mul_sum]; exact mul_nonneg hc hu

theorem marginal [Fintype Ξ] {F : Ω × Ξ → ℝ} (h : Cone F) :
    Cone (fun x => ∑ y, F (x,y)) := by
  induction h with
  | @char F h =>
    have h₁ : Cone (fun x : Ω => F (x,Bits.zero)) := by
      apply Cone.comp (Cone.char h) (u := fun x => (x,Bits.zero))
      intro x y
      exact Prod.ext rfl (Bits.left _).symm
    have h₂ : Cone (fun y : Ξ => F (Bits.zero,y)) := by
      apply Cone.comp (Cone.char h) (u := fun y => (Bits.zero,y))
      intro x y
      exact Prod.ext (Bits.left _).symm rfl
    have e (x : Ω) (y : Ξ) : F (x,y) = F (Bits.zero,y) * F (x,Bits.zero) := by
      rw [← h, show ((Bits.zero,y) ⊞ₓ (x,Bits.zero)) = (x,y) from
        Prod.ext (Bits.left _) (Bits.right _)]
    have eq : (fun x => ∑ y, F (x,y)) = (fun x => (∑ y : Ξ, F (Bits.zero,y)) * F (x,Bits.zero)) := by
      funext x
      rw [sum_mul]
      exact sum_congr rfl fun y _ => e x y
    rw [eq]
    exact h₁.scale _ h₂.sum_nonneg
  | add _ _ hu hv => simp only [sum_add_distrib]; exact hu.add hv
  | scale c hc _ hu => simp only [← mul_sum]; exact hu.scale c hc

def sig (b : Bool) : ℝ := if b then -1 else 1

theorem spin {a : Ω → Bool} (ha : Lin a) : Cone (fun x => sig (a x)) := by
  apply Cone.char
  intro x y
  rw [ha]
  cases a x <;> cases a y <;> norm_num [sig,Bits.op]

theorem equal {a b : Ω → Bool} (ha : Lin a) (hb : Lin b) :
    Cone (fun x => if a x = b x then 1 else 0) := by
  have eq (x : Ω) : (if a x = b x then (1:ℝ) else 0) =
      (1/2)*(1+sig (a x)*sig (b x)) := by
    cases a x <;> cases b x <;> norm_num [sig]
  simp_rw [eq]
  exact (one.add ((spin ha).mul (spin hb))).scale (1/2) (by norm_num)

theorem pin {a : Ω → Bool} (ha : Lin a) : Cone (fun x => if a x = false then 1 else 0) :=
  equal ha (b := fun _ => false) (fun _ _ => rfl)

theorem single_pin [Fintype Ω] {a : Ω → Bool} (hf : Cone f) (ha : Lin a) :
    ∑ x, f x ≤ 2 * ∑ x, if a x = false then f x else 0 := by
  have e (x : Ω) : 2 * (if a x = false then f x else 0) =
      f x + f x * sig (a x) := by cases a x <;> simp [sig]; ring
  rw [mul_sum]
  simp_rw [e,sum_add_distrib]
  exact le_add_of_nonneg_right (hf.mul (spin ha)).sum_nonneg

theorem pins [Fintype Ω] {ι : Type*} (T : Finset ι)
    (a : ι → Ω → Bool) (ha : ∀ i, Lin (a i)) (hf : Cone f) :
    (∑ x, f x) ≤ 2 ^ T.card *
      ∑ x, if ∀ i ∈ T, a i x = false then f x else 0 := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i T hi ih =>
    have hg : Cone (fun x => if a i x = false then f x else 0) := by
      simpa only [ite_mul, one_mul, zero_mul] using (pin (ha i)).mul hf
    have h := (single_pin hf (ha i)).trans
      (mul_le_mul_of_nonneg_left (ih hg) (by norm_num))
    rw [← mul_assoc, ← pow_succ'] at h
    rw [card_insert_of_notMem hi]
    apply h.trans
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases hi : a i x = false <;> simp [hi]

end Cone
end
end IceEntropy.PositiveExpansion
