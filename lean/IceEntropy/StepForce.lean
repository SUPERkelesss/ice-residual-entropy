module

public import IceEntropy.StepProblem
public import IceEntropy.PlaneMix
public import IceEntropy.PlaneSupport

public section
namespace IceEntropy.StepProblem
open Set LogGeometry PlaneClass
noncomputable section

variable {a : ℝ} {L U : P → ℝ}

theorem value_convex (m : Medium L) (W : ℝ → P → ℝ)
    (hw : ∀ y ∈ Icc 0 (1/8), Solution L y (W y)) :
    ConvexOn ℝ (Icc 0 (1/8)) (fun y => energy L strip (W y)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht he
  have hz := (convex_Icc (0:ℝ) (1/8)) hx hy hs ht he
  have et : 1-s = t := sub_eq_of_eq_add' he.symm
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,sub_nonneg.mp (et.symm ▸ ht : 0 ≤ 1-s)⟩
  have u := hw x hx
  have v := hw y hy
  have pin : Pinned (s • x + t • y) (blend s (W x) (W y)) := by
    refine ⟨u.pin.lip.blend v.pin.lip hs', ?_, ?_⟩
    · simp only [blend, et, u.pin.center, v.pin.center, smul_eq_mul]
    · intro z
      simp only [blend, (u.pin.sides z).1, (u.pin.sides z).2, (v.pin.sides z).1,
        (v.pin.sides z).2, mul_zero, add_zero, and_self]
  obtain ⟨fi,le⟩ := blend_energy m.mat u.pin.lip v.pin.lip hs' u.finite v.finite
  rw [et] at le
  exact ((hw _ hz).2.2 _ pin fi).trans le

theorem supporting_force (m : Medium L) (ha : a ∈ Ioo 0 (1/8)) (h : Solution L a U) :
    ∃ c : ℝ, ∀ y ∈ Icc 0 (1/8), ∀ V, Pinned y V → FiniteCost L strip V →
      energy L strip U + c*(y-a) ≤ energy L strip V := by
  classical
  let W := fun y : ℝ => if hy : y ∈ Icc 0 (1/8) then (exists_solution m hy).choose else U
  have hw : ∀ y ∈ Icc 0 (1/8), Solution L y (W y) := by
    intro y hy
    simp only [W, dite_eq_left hy]
    exact (exists_solution m hy).choose_spec
  have u := hw a (Ioo_subset_Icc_self ha)
  obtain ⟨c,hc⟩ := scalar_support (value_convex m W hw) ha
  refine ⟨c, fun y hy V pin fi => ?_⟩
  exact (add_le_add_left (h.2.2 _ u.pin u.finite) _).trans
    ((hc y hy).trans ((hw y hy).2.2 V pin fi))

end
end IceEntropy.StepProblem
