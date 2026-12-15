module

public import IceEntropy.StepForce
public import IceEntropy.PlaneClip
import Mathlib.Tactic.Linarith

public section
namespace IceEntropy.StepProblem
open Set LogGeometry PlaneClass

variable {L U : P → ℝ} {a : ℝ}

theorem solution_pos (m : Medium L) (ha : 0 < a) (h : Solution L a U) :
    0 < energy L strip U := by
  by_contra! he
  let A := {V | BoundedSlope V}
  have u : Least L strip A U :=
    ⟨h.pin.lip, h.finite, fun _ hv _ => he.trans (nonnegative_energy m.mat strip hv)⟩
  have v : Least L strip A (fun _ => 0) :=
    ⟨lip_const m.mat 0, finite_const m.zero strip 0, fun _ hv _ =>
      (energy_const m.zero strip 0).trans_le (nonnegative_energy m.mat strip hv)⟩
  have eq := least_horiz m.mat m.strict u v h.pin.lip (lip_const m.mat 0)
    (h.pin.lip.mid (lip_const m.mat 0))
  have hc := eq_on_full h.pin.lip (lip_const m.mat 0) m.mat.x.le m.mat.z.le
    (by norm_num : (-1/4 : ℝ) < 1/4) (fun z => (h.pin.sides z).1) eq 0
    (by constructor <;> norm_num) 0
  exact ha.ne (hc.symm.trans h.pin.center)

theorem force_pos (m : Medium L) (ha : a ∈ Ioo 0 (1/8)) (h : Solution L a U) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Icc 0 (1/8), ∀ V, Pinned y V → FiniteCost L strip V →
      energy L strip U + c*(y-a) ≤ energy L strip V := by
  obtain ⟨c,hc⟩ := supporting_force m ha h
  refine ⟨c, ?_, hc⟩
  have pin : Pinned 0 (fun _ => 0) := ⟨lip_const m.mat 0,rfl,fun _ => ⟨rfl,rfl⟩⟩
  have le := hc 0 (by constructor <;> norm_num) _ pin (finite_const m.zero strip 0)
  rw [energy_const m.zero] at le
  by_contra! hn
  linarith only [solution_pos m ha.1 h, le, mul_nonpos_of_nonpos_of_nonneg hn ha.1.le]

end IceEntropy.StepProblem
