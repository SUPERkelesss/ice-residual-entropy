module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A measurable choice on the line sP-Q=h(s) with uniform distance
from every face of the centered rectangle. The sign jump in P at zero
does not affect the continuous bound on its absolute value. -/

@[expose] public section
namespace IceEntropy.AngularAnchor
open Set
noncomputable section

def P (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) :=
  (if 0 ≤ s then 1 else -1) * a * h s / (a*|s|+b)

def Q (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) :=
  -b * h s / (a*|s|+b)

variable {a b u v : ℝ} {h : ℝ → ℝ}

theorem measurable_P (a b : ℝ) (ch : Continuous h) : Measurable (P a b h) := by
  have m : Measurable (fun s : ℝ => if 0 ≤ s then (1 : ℝ) else -1) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact ((m.mul measurable_const).mul ch.measurable).div
    ((measurable_const.mul continuous_id.abs.measurable).add measurable_const)

theorem measurable_Q (a b : ℝ) (ch : Continuous h) : Measurable (Q a b h) :=
  (measurable_const.mul ch.measurable).div
    ((measurable_const.mul continuous_id.abs.measurable).add measurable_const)

private theorem denom (ha : 0 < a) (hb : 0 < b) (s : ℝ) : 0 < a*|s|+b :=
  add_pos_of_nonneg_of_pos (mul_nonneg ha.le (abs_nonneg _)) hb

theorem line (ha : 0 < a) (hb : 0 < b) (h : ℝ → ℝ) (s : ℝ) :
    s * P a b h s - Q a b h s = h s := by
  unfold P Q
  rw [← mul_div_assoc, ← sub_div, div_eq_iff (denom ha hb s).ne']
  by_cases hs : 0 ≤ s
  · rw [ite_eq_left hs, abs_of_nonneg hs]
    ring
  · rw [ite_eq_right hs, abs_of_neg (not_le.mp hs)]
    ring

theorem anchor (ha : 0 < a) (hb : 0 < b) (ch : Continuous h)
    (margin : ∀ s ∈ Icc u v, |h s| < a*|s|+b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc u v, s * P a b h s - Q a b h s = h s ∧
      |P a b h s| ≤ a-δ ∧ |Q a b h s| ≤ b-δ := by
  by_cases huv : u ≤ v
  · let r := fun s => |h s| / (a*|s|+b)
    have cr : Continuous r := ch.abs.div
      ((continuous_const.mul continuous_id.abs).add continuous_const)
      (fun s => (denom ha hb s).ne')
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) cr.continuousOn
    have lt : r t < 1 := (div_lt_one (denom ha hb t)).mpr (margin t ht)
    refine ⟨min (a*(1-r t)) (b*(1-r t)),
      lt_min (mul_pos ha (sub_pos.mpr lt)) (mul_pos hb (sub_pos.mpr lt)),?_⟩
    intro s hs
    have ep : |P a b h s| = a * r s := by
      unfold P r
      rw [abs_div,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos (denom ha hb s)]
      split <;> simp [mul_div_assoc]
    have eq : |Q a b h s| = b * r s := by
      unfold Q r
      rw [abs_div,abs_mul,abs_neg,abs_of_pos hb,abs_of_pos (denom ha hb s),mul_div_assoc]
    refine ⟨line ha hb h s,?_,?_⟩
    · rw [ep]
      linarith [mul_le_mul_of_nonneg_left (hm hs) ha.le,
        min_le_left (a*(1-r t)) (b*(1-r t))]
    · rw [eq]
      linarith [mul_le_mul_of_nonneg_left (hm hs) hb.le,
        min_le_right (a*(1-r t)) (b*(1-r t))]
  · exact ⟨1,one_pos,fun _ hs => (huv (hs.1.trans hs.2)).elim⟩

theorem tent {s y : ℝ} (lo : 0 ≤ y) (hi : y ≤ max s 0 / 2) :
    |y| < (1/2)*|s| + 1/2 := by
  rw [abs_of_nonneg lo]
  linarith [max_le (le_abs_self s) (abs_nonneg s)]

theorem sawtooth {s y : ℝ} (lo : min (s/2) 0 - 1 < y) (hi : y ≤ min (s/2) 0) :
    |y| < (1/2)*|s| + 1 := by
  rw [abs_of_nonpos (hi.trans (min_le_right _ _))]
  have le : -|s|/2 ≤ min (s/2) 0 :=
    le_min (by linarith [neg_le_abs s]) (by linarith [abs_nonneg s])
  linarith

end
end IceEntropy.AngularAnchor
