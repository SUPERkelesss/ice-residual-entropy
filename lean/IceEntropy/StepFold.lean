module

public import IceEntropy.StepProblem
public import IceEntropy.PlanePeriod
public import IceEntropy.PlaneFlip
public import IceEntropy.PlaneStripActions
import all IceEntropy.PlaneStripActions

public section
namespace IceEntropy.StepProblem
open Set MeasureTheory LogGeometry SlabIntegral PlaneClass

variable {L U : P → ℝ} (m : Medium L) (h : BoundedSlope U)
  (p : Period 1 0 U) (anti : ∀ x z, U (x+1/2,z) = -U (x,z))

private noncomputable abbrev rightHalf := Ico (1/4:ℝ) (3/4) ×ˢ Ioi (0:ℝ)

private theorem halves :
    Ico (-1/4:ℝ) (-1/4+1) ×ˢ Ioi (0:ℝ) = half ∪ rightHalf := by
  unfold half interval rightHalf
  rw [← union_prod, Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  norm_num

include m h anti in
private theorem halves_eq :
    (FiniteCost L half U ↔ FiniteCost L rightHalf U) ∧
    energy L half U = energy L rightHalf U := by
  have eq : shift (1/2) 0 U = invert U := by
    funext x
    simp only [shift, add_zero, anti, invert, Pi.neg_apply]
  have e := PlaneClass.strip_shift (1/4) (3/4) (1/2) L U
  rw [show (1:ℝ)/4-1/2 = -1/4 by norm_num, show (3:ℝ)/4-1/2 = 1/4 by norm_num, eq,
    finite_invert m.mat h m.neg, energy_invert m.mat h m.neg] at e
  exact e

include m h p anti

theorem finite_fold : FiniteCost L (cell 1) U ↔ FiniteCost L half U := by
  rw [← p.finite_shift one_pos m.mat h (-1/4), halves]
  unfold FiniteCost
  rw [integrableOn_union]
  exact ⟨And.left, fun i => ⟨i,(halves_eq m h anti).1.mp i⟩⟩

theorem energy_fold (i : FiniteCost L half U) : energy L (cell 1) U = 2 * energy L half U := by
  obtain ⟨fi,en⟩ := halves_eq m h anti
  have dis : Disjoint half rightHalf := by
    exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1.1) hx.1.2
  rw [← p.energy_shift_eq one_pos m.mat h (-1/4), halves, two_mul]
  unfold energy at en ⊢
  rw [setIntegral_union dis (measurableSet_Ico.prod measurableSet_Ioi) i (fi.mp i), en]

end IceEntropy.StepProblem
