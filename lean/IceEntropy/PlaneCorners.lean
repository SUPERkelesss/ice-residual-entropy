module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
Kernel-checked numerical and directional estimates in plane-corners-alternate.md.
The angular variational lemma and the entropy estimates before substitution
of the numerical constants are mathematical arguments in that manuscript.
-/

public section
namespace IceEntropy.PlaneCorners
open Real

set_option exponentiation.threshold 600

noncomputable def binary (x : ℝ) := -x * log x - (1-x)*log (1-x)
@[expose] noncomputable def κ : ℝ := 81/200

theorem kappa_eq : κ = 81/200 := rfl

set_option maxHeartbeats 2000000 in
/-- The Bethe cost divided by 3/20 is strictly less than κ. -/
theorem center :
    log (23181/10000) - 2*log 3 - binary (13/20) + 3*binary (9/20) <
      κ*(3/20) := by
  have h : ((23181/10000 : ℝ)/3^2)^20 * ((13/20)^13*(7/20)^7) /
      ((9/20)^27*(11/20)^33) < (1+243/(200*200))^200 := by norm_num
  have ha := log_lt_log (by positivity) h
  rw [log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_pow, log_div (by positivity) (by positivity), log_pow,
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at ha
  have hb := log_le_sub_one_of_pos
    (show (0:ℝ) < 1+243/(200*200) by norm_num)
  unfold binary κ
  rw [show (1:ℝ)-13/20 = 7/20 by norm_num, show (1:ℝ)-9/20 = 11/20 by norm_num]
  norm_num only [Nat.cast_ofNat] at ha
  linarith

set_option maxHeartbeats 2000000 in
/-- At saturation the constant term is larger than .477. -/
theorem facet : (477:ℝ)/1000 < 2*log (3/2)-1/3 := by
  have h : (1:ℝ) < (3/2)*(1-2431/(6000*500))^500 := by norm_num
  have ha := log_lt_log zero_lt_one h
  rw [log_one, log_mul (by positivity) (by norm_num), log_pow] at ha
  have hb := log_le_sub_one_of_pos
    (show (0:ℝ) < 1-2431/(6000*500) by norm_num)
  norm_num only [Nat.cast_ofNat] at ha
  linarith

/-- Combining the two honeycomb estimates when the distances have opposite signs. -/
theorem opposite (x y : ℝ) :
    8/9*((x+y)/2)^2 ≤ (4/3*x^2+2/3*y^2)/2 := by
  nlinarith [sq_nonneg (2*x-y)]

theorem same (x y : ℝ) (h : 0 ≤ x*y) :
    8/9*((x-y)/2)^2 ≤ (2/3*x^2+2/3*y^2)/2 := by
  nlinarith [sq_nonneg x,sq_nonneg y]

/-- A subgradient in D with vertical coefficient a and horizontal coefficient g.
All inequalities here are consequences of the indicated coordinate permutations. -/
structure SupportOrder (p w a g : ℝ) : Prop where
  swap01 : 0 < g → p/3 ≤ w
  swap10 : g < 0 → w ≤ p/3
  swap31 : w < 3*p → 0 ≤ a
  swapComplement : w < p → g ≤ a
  swap30 : -p < w → -g ≤ a

theorem third (p q w₁ w₂ a₁ a₂ g : ℝ) (hp : 0 < p) (hq : q < p/3)
    (hg : 0 < g) (hw : w₁-w₂ = 2*q)
    (h₁ : SupportOrder p w₁ a₁ g) (h₂ : SupportOrder p w₂ a₂ (-g)) :
    g ≤ (a₁+a₂)/2 := by
  have h₃ := h₁.swap01 hg
  have h₄ := h₂.swap10 (by linarith)
  have h₅ := h₁.swapComplement (by linarith)
  have h₆ := h₂.swap30 (by linarith)
  linarith

theorem whole (p q w₁ w₂ a₁ a₂ g : ℝ) (hp : 0 < p) (hq : q < p)
    (hg : 0 < g) (hw : w₁-w₂ = 2*q)
    (h₁ : SupportOrder p w₁ a₁ g) (h₂ : SupportOrder p w₂ a₂ (-g)) :
    g/2 ≤ (a₁+a₂)/2 := by
  have h₄ := h₂.swap10 (by linarith)
  have h₅ := h₁.swap31 (by linarith)
  have h₆ := h₂.swap31 (by linarith)
  by_cases hv : w₁ < p
  · linarith [h₁.swapComplement hv]
  · have h₇ := h₂.swap30 (by linarith)
    linarith

/-- The intersection of the four center slope bounds. -/
theorem origin (a₁ a₂ g : ℝ)
    (h₁ : |a₁+g/3| ≤ κ) (h₂ : |a₂-g/3| ≤ κ)
    (h₃ : |a₁/3+g| ≤ κ) :
    |g| ≤ 3*κ/2 ∧ (a₁+a₂)/2 ≤ κ ∧ (a₁+a₂)/2 ≤ 2*κ-4*g/3 := by
  rw [abs_le] at h₁ h₂ h₃
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem origin_small (a g s : ℝ) (ha : a ≤ κ) (hb : a ≤ 2*κ-4*g/3)
    (hs : 0 ≤ s) (hs' : s ≤ 4/3) :
    a+s*g ≤ κ*(1+3*s/4) := by
  by_cases h : g ≤ 3*κ/4
  · nlinarith [mul_le_mul_of_nonneg_left h hs]
  · nlinarith [mul_nonneg (show 0 ≤ 4/3-s by linarith)
                         (show 0 ≤ g-3*κ/4 by linarith)]

theorem origin_large (a g s : ℝ) (hb : a ≤ 2*κ-4*g/3) (hg : g ≤ 3*κ/2)
    (hs : 4/3 ≤ s) : a+s*g ≤ 3*κ/2*s := by
  nlinarith [mul_nonneg (show 0 ≤ s-4/3 by linarith)
                         (show 0 ≤ 3*κ/2-g by linarith)]

/-- Quantitative separation of the upper and lower envelopes for every real d. -/
theorem separation (d : ℝ) :
    17559/2000000 ≤ (477/1000+8/9*d^2)-(κ/2+12*κ/5*d) := by
  unfold κ
  nlinarith [sq_nonneg (d-2187/4000)]

theorem no_tent (d cost : ℝ)
    (hl : 477/1000+8/9*d^2 < cost) (hu : cost ≤ κ/2+12*κ/5*d) : False := by
  linarith [separation d]

end IceEntropy.PlaneCorners
