module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The four-port colour tensor and the cost of even flips. -/

@[expose] public section

namespace IceEntropy.ColorVertex

open Finset
noncomputable section

abbrev Ports := Fin 4 → Bool

def wNat (x : Ports) : ℕ :=
  if ∀ i, x i = x 0 then 3 else if (univ.filter fun i => x i).card = 2 then 1 else 0

def w (x : Ports) : ℝ := wNat x

def pair (x : Ports) (i j k l : Fin 4) : ℕ :=
  if x i = x j ∧ x k = x l then 1 else 0

theorem w_eq_pairings (x : Ports) :
    w x = (pair x 0 1 2 3 : ℝ) + pair x 0 2 1 3 + pair x 0 3 1 2 := by
  have h : ∀ y : Ports, wNat y = pair y 0 1 2 3 + pair y 0 2 1 3 + pair y 0 3 1 2 := by
    decide +kernel
  rw [w, h]
  push_cast
  rfl

def flip (S : Finset (Fin 4)) (x : Ports) : Ports :=
  fun i => if i ∈ S then !(x i) else x i

set_option maxHeartbeats 1000000 in
theorem flip_zero_iff (S : Finset (Fin 4)) (x : Ports) (he : Even S.card) :
    w (flip S x) = 0 ↔ w x = 0 := by
  have h : ∀ T : Finset (Fin 4), T.card % 2 = 0 → ∀ y : Ports,
      wNat (flip T y) = 0 ↔ wNat y = 0 := by
    decide +kernel
  simpa [w] using h S (Nat.even_iff.mp he) x

/-- On the zero-weight sector use the neutral factor. -/
def ratio (S : Finset (Fin 4)) (x : Ports) : ℝ :=
  if w x = 0 then 1 else w (flip S x) / w x

theorem flip_weight (S : Finset (Fin 4)) (x : Ports) (he : Even S.card) :
    w (flip S x) = w x * ratio S x := by
  unfold ratio
  split
  · rename_i hz
    rw [(flip_zero_iff S x he).mpr hz, hz, zero_mul]
  · rename_i hn
    rw [mul_div_cancel₀ _ hn]

theorem ratio_bounds (S : Finset (Fin 4)) (x : Ports) (he : Even S.card) :
    1 / 3 ≤ ratio S x ∧ ratio S x ≤ 3 := by
  have values (y : Ports) (hy : w y ≠ 0) : w y = 1 ∨ w y = 3 := by
    unfold w wNat at *
    split_ifs at * <;> norm_num at *
  unfold ratio
  split
  · norm_num
  · rename_i hn
    have hf := (flip_zero_iff S x he).not.mpr hn
    rcases values x hn with h | h <;> rcases values _ hf with g | g <;> norm_num [h,g]

theorem ratio_pos (S : Finset (Fin 4)) (x : Ports) (he : Even S.card) :
    0 < ratio S x := lt_of_lt_of_le (by norm_num) (ratio_bounds S x he).1

@[simp] theorem ratio_empty (x : Ports) : ratio ∅ x = 1 := by
  have h : flip ∅ x = x := by funext i; simp [flip]
  unfold ratio
  rw [h]
  split <;> simp_all

theorem prod_ratio {V : Type*} [Fintype V] (W : Finset V)
    (x : V → Ports) (S : V → Finset (Fin 4)) (he : ∀ v, Even (S v).card)
    (hout : ∀ v, v ∉ W → ratio (S v) (x v) = 1) :
    let R := ∏ v ∈ W, ratio (S v) (x v)
    0 < R ∧ R ≤ 3 ^ W.card ∧
      (∏ v, w (flip (S v) (x v))) = (∏ v, w (x v)) * R := by
  refine ⟨prod_pos (fun v _ => ratio_pos _ _ (he v)), ?_, ?_⟩
  · rw [← prod_const]
    exact prod_le_prod₀ (fun v _ => (ratio_pos _ _ (he v)).le)
      (fun v _ => (ratio_bounds _ _ (he v)).2)
  · simp_rw [fun v => flip_weight (S v) (x v) (he v), prod_mul_distrib]
    rw [prod_subset (subset_univ W) (fun v _ hv => hout v hv)]

end
end IceEntropy.ColorVertex
