module

public import IceEntropy.ColorVertex
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! The unnormalized two-colour change of basis on vertices and wires. -/

@[expose] public section

namespace IceEntropy.FourierVertex

open ColorVertex Finset
noncomputable section

def ice (x : Ports) : ℝ := if (univ.filter fun i => x i).card = 2 then 1 else 0

def phase (s x y : Bool) : ℂ :=
  if y then (if s then Complex.I else -Complex.I) * (if x then -1 else 1) else 1

theorem wire (x z : Bool) :
    ∑ y : Bool, phase true x y * phase false z y = if x = z then (2 : ℂ) else 0 := by
  cases x <;> cases z <;> norm_num [phase, Complex.I_mul_I]

private def active (y : Ports) := univ.filter fun i => y i

private def coeff (x y : Ports) : ℤ :=
  if (active x).card = 2 then ∏ i ∈ active y, if x i then -1 else 1 else 0

set_option maxHeartbeats 1000000 in
private theorem table : ∀ y : Ports,
    let c := ∑ x : Ports, coeff x y
    let m := (active y).card
    (c = 0 ∧ wNat y = 0) ∨ (m = 2 ∧ c = -2 ∧ wNat y = 1) ∨
      ((m = 0 ∨ m = 4) ∧ c = 6 ∧ wNat y = 3) := by
  decide +kernel

private theorem term (s : Bool) (x y : Ports) :
    (ice x : ℂ) * ∏ i, phase s (x i) (y i) =
    (if s then Complex.I else -Complex.I) ^ (active y).card * (coeff x y : ℂ) := by
  unfold phase
  rw [← prod_filter (fun i => y i = true) (fun i =>
    (if s then Complex.I else -Complex.I) * (if x i then -1 else 1)), prod_mul_distrib,
    prod_const]
  by_cases h : (active x).card = 2
  · simp [ice, coeff, active, show (univ.filter fun i => x i).card = 2 from h, Int.cast_prod,
      Int.cast_ite]
  · simp [ice, coeff, active, show (univ.filter fun i => x i).card ≠ 2 from h]

theorem vertex (s : Bool) (y : Ports) :
    ∑ x : Ports, (ice x : ℂ) * ∏ i, phase s (x i) (y i) = 2 * (ColorVertex.w y : ℂ) := by
  simp_rw [term, ← mul_sum, ← Int.cast_sum, w]
  rcases table y with ⟨hc, hw⟩ | ⟨hm, hc, hw⟩ | ⟨hm | hm, hc, hw⟩ <;>
    cases s <;> norm_num [*, Complex.I_sq]
  rw [show 4 = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]
  norm_num

end
end IceEntropy.FourierVertex
