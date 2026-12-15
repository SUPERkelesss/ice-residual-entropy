module

public import IceEntropy.StepProblem
public import IceEntropy.PlanePeriod
public import IceEntropy.PlaneFlip
public import IceEntropy.PlaneShift
public import IceEntropy.PlaneXFlip
public import IceEntropy.PlaneMix
import Mathlib.Tactic.Ring

public section
namespace IceEntropy.StepProblem
open Set LogGeometry PlaneClass

theorem symmetrize {L U : P → ℝ} (m : Medium L) (h : BoundedSlope U)
    (p : Period 1 0 U) (i : FiniteCost L (cell 1) U) :
    ∃ V, BoundedSlope V ∧ Period 1 0 V ∧
      (∀ x z, V (x+1/2,z) = -V (x,z)) ∧ (∀ x z, V (-x,z) = V (x,z)) ∧
      V (0,0) = (U (0,0)-U (1/2,0))/2 ∧ FiniteCost L (cell 1) V ∧
      energy L (cell 1) V ≤ energy L (cell 1) U := by
  have ht : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
  let A := invert (shift (1/2) 0 U)
  have ha : BoundedSlope A := (h.shift (1/2) 0).invert
  have ia : FiniteCost L (cell 1) A :=
    (finite_invert m.mat (h.shift (1/2) 0) m.neg).mpr
      ((p.finite_translate one_pos m.mat h (1/2) 0).mpr i)
  have ea : energy L (cell 1) A = energy L (cell 1) U :=
    (energy_invert m.mat (h.shift (1/2) 0) m.neg).trans
      (p.energy_translate one_pos m.mat h (1/2) 0)
  let W := blend (1/2) U A
  have w : BoundedSlope W := h.blend ha ht
  obtain ⟨iw,ew⟩ := blend_energy m.mat h ha ht i ia
  rw [ea] at ew
  have anti (x z : ℝ) : W (x+1/2,z) = -W (x,z) := by
    simp only [W,blend,A,invert,Pi.neg_apply,shift,add_zero,
      show x+1/2+1/2 = x+1 by ring,p x z]
    ring
  have per {F : P → ℝ} (e : ∀ x z, F (x+1/2,z) = -F (x,z)) : Period 1 0 F := by
    intro x z
    rw [show x+1 = x+1/2+1/2 by ring,e,e,neg_neg,add_zero]
  have pw := per anti
  let B := invert (PlaneClass.flip 0 0 W)
  have hb : BoundedSlope B := (w.flip 0 0).invert
  have ib : FiniteCost L (cell 1) B :=
    (finite_invert m.mat (w.flip 0 0) m.neg).mpr
      ((pw.finite_flip one_pos m.mat w m.even 0 0).mpr iw)
  have eb : energy L (cell 1) B = energy L (cell 1) W :=
    (energy_invert m.mat (w.flip 0 0) m.neg).trans
      (pw.energy_flip one_pos m.mat w m.even 0 0)
  let V := blend (1/2) W B
  obtain ⟨iv,ev⟩ := blend_energy m.mat w hb ht iw ib
  rw [eb] at ev
  have form (x z : ℝ) : V (x,z) = (W (x,z)+W (-x,z))/2 := by
    simp only [V,blend,B,invert,Pi.neg_apply,PlaneClass.flip,zero_sub,neg_neg]
    ring
  have av (x z : ℝ) : V (x+1/2,z) = -V (x,z) := by
    have e := anti (-(x+1/2)) z
    rw [show -(x+1/2)+1/2 = -x by ring] at e
    rw [form,form,anti,e]
    ring
  refine ⟨V,w.blend hb ht,per av,av,?_,?_,iv,?_⟩
  · intro x z
    rw [form,form,neg_neg,add_comm]
  · rw [form,neg_zero]
    simp only [W,blend,A,invert,Pi.neg_apply,shift,add_zero,zero_add]
    ring
  · change energy L (cell 1) W ≤ _ at ew
    change energy L (cell 1) V ≤ _ at ev
    linarith only [ew,ev]

end IceEntropy.StepProblem
