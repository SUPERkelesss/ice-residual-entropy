module

public import IceEntropy.PlanePeriod
import all IceEntropy.PlanePeriod
import all IceEntropy.PlaneGradient
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {w m a b : ℝ} {L U : P → ℝ}
open AngularDomination

def flip (t c : ℝ) (U : P → ℝ) (p : P) := c - U (t-p.1,p.2)

theorem Lip.flip (h : Lip a b U) (t c : ℝ) : Lip a b (flip t c U) := by
  constructor
  · intro x y z
    simpa only [PlaneClass.flip, sub_sub_sub_cancel_left] using h.x (t-y) (t-x) z
  · intro x y z
    simpa only [PlaneClass.flip, sub_sub_sub_cancel_left, abs_sub_comm z y] using h.z (t-x) z y

theorem Period.flip (h : Period w m U) (t c : ℝ) : Period w m (flip t c U) := by
  intro x z
  have e := h (t-(x+w)) z
  rw [show t-(x+w)+w = t-x by ring] at e
  simp only [PlaneClass.flip, e]
  ring

@[simp] theorem flip_flip (t c : ℝ) (U : P → ℝ) : flip t c (flip t c U) = U := by
  funext p
  simp [flip]

theorem slope_flip (t c : ℝ) (U : P → ℝ) (p : P) :
    slope (flip t c U) p = ((slope U (t-p.1,p.2)).1, -(slope U (t-p.1,p.2)).2) := by
  simp only [PlaneGradient.slope, flip, deriv_const_sub,
    deriv_comp_const_sub (fun x => U (x,p.2)) t p.1, neg_neg]

section
variable (mat : Material a b L) (lip : Lip a b U)
  (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
include mat lip even

private theorem row_flip (t c w : ℝ) :
    row L (flip t c U) 0 w = row L U (t-w) (t-w+w) := by
  funext z
  simp only [row, cost, Function.comp_apply, slope_flip, fun p => even _ (lip.mem mat.x.le mat.z.le p)]
  simpa only [sub_zero, sub_add_cancel] using
    intervalIntegral.integral_comp_sub_left (fun x => L (slope U (x,z))) t (a := 0) (b := w)
end

section
variable (h : Period w m U) (hw : 0 < w) (mat : Material a b L) (lip : Lip a b U)
  (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
include h hw mat lip even

theorem Period.finite_flip (t c : ℝ) :
    FiniteCost L (cell w) (PlaneClass.flip t c U) ↔ FiniteCost L (cell w) U := by
  rw [← h.finite_shift hw mat lip (t-w), cell, finite_row mat (lip.flip t c) hw.le,
    finite_row mat lip (le_add_of_nonneg_right hw.le), row_flip mat lip even]

theorem Period.energy_flip (t c : ℝ) :
    energy L (cell w) (PlaneClass.flip t c U) = energy L (cell w) U := by
  by_cases hf : FiniteCost L (cell w) U
  · have ht := (h.finite_flip hw mat lip even t c).mpr hf
    rw [← h.energy_shift_eq hw mat lip (t-w), cell, energy_row hw.le ht,
      energy_row (le_add_of_nonneg_right hw.le) ((h.finite_shift hw mat lip (t-w)).mpr hf),
      row_flip mat lip even]
  have hs := mt (h.finite_flip hw mat lip even t c).mp hf
  unfold FiniteCost IntegrableOn at hs hf
  unfold energy
  rw [integral_undef hs, integral_undef hf]
end

def invert (U : P → ℝ) := -U

theorem Lip.invert (h : Lip a b U) : Lip a b (invert U) := by
  constructor
  · intro x y z
    simpa only [PlaneClass.invert, Pi.neg_apply, neg_sub_neg, abs_sub_comm y x] using h.x y x z
  · intro x y z
    simpa only [PlaneClass.invert, Pi.neg_apply, neg_sub_neg, abs_sub_comm z y] using h.z x z y

theorem Period.invert (h : Period w m U) : Period w (-m) (invert U) := by
  intro x z
  simp only [PlaneClass.invert, Pi.neg_apply, h x z, neg_add]

@[simp] theorem invert_invert (U : P → ℝ) : invert (invert U) = U := neg_neg U

theorem slope_invert (U : P → ℝ) (p : P) : slope (invert U) p = -slope U p := by
  ext <;> simp [PlaneGradient.slope, invert]

variable (mat : Material a b L) (lip : Lip a b U) (even : ∀ p ∈ rect a b, L (-p) = L p)
include mat lip even

theorem cost_invert : cost L (invert U) = cost L U := by
  funext p
  simp only [cost, Function.comp_apply, slope_invert, even _ (lip.mem mat.x.le mat.z.le p)]

theorem finite_invert {Ω : Set P} : FiniteCost L Ω (invert U) ↔ FiniteCost L Ω U := by
  rw [FiniteCost, FiniteCost, cost_invert mat lip even]

theorem energy_invert {Ω : Set P} : energy L Ω (invert U) = energy L Ω U := by
  rw [energy, energy, cost_invert mat lip even]

end
end IceEntropy.PlaneClass
