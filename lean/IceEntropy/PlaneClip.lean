module

public import IceEntropy.PlaneLattice
import all IceEntropy.PlaneGradient

public section
namespace IceEntropy.PlaneClass
open MeasureTheory LogGeometry SlabIntegral PlaneGradient

variable {a b : ℝ} {L U : P → ℝ} {Ω : Set P}

theorem lip_const (m : Material a b L) (c : ℝ) : Lip a b (fun _ => c) := by
  constructor
  · intro x y z
    simpa only [sub_self, abs_zero] using mul_nonneg m.x.le (abs_nonneg (x-y))
  · intro x y z
    simpa only [sub_self, abs_zero] using mul_nonneg m.z.le (abs_nonneg (y-z))

theorem cost_const (zero : L (0,0) = 0) (c : ℝ) : cost L (fun _ => c) = 0 := by
  funext p
  simp [cost, PlaneGradient.slope, zero]

theorem finite_const (zero : L (0,0) = 0) (Ω : Set P) (c : ℝ) :
    FiniteCost L Ω (fun _ => c) := by
  rw [FiniteCost, cost_const zero]
  exact integrable_zero _ _ _

theorem energy_const (zero : L (0,0) = 0) (Ω : Set P) (c : ℝ) :
    energy L Ω (fun _ => c) = 0 := by
  simp [energy, cost_const zero]

theorem clip_max (m : Material a b L) (zero : L (0,0) = 0) (h : Lip a b U)
    (i : FiniteCost L Ω U) (c : ℝ) :
    FiniteCost L Ω (U ⊔ fun _ => c) ∧ energy L Ω (U ⊔ fun _ => c) ≤ energy L Ω U := by
  obtain ⟨_,hi,eq⟩ := lattice m h (lip_const m c) i (finite_const zero Ω c)
  rw [energy_const zero, add_zero] at eq
  exact ⟨hi, (le_add_of_nonneg_left (nonnegative_energy m Ω (h.min (lip_const m c)))).trans_eq eq⟩

theorem clip_min (m : Material a b L) (zero : L (0,0) = 0) (h : Lip a b U)
    (i : FiniteCost L Ω U) (c : ℝ) :
    FiniteCost L Ω (U ⊓ fun _ => c) ∧ energy L Ω (U ⊓ fun _ => c) ≤ energy L Ω U := by
  obtain ⟨lo,_,eq⟩ := lattice m h (lip_const m c) i (finite_const zero Ω c)
  rw [energy_const zero, add_zero] at eq
  exact ⟨lo, (le_add_of_nonneg_right (nonnegative_energy m Ω (h.max (lip_const m c)))).trans_eq eq⟩

end IceEntropy.PlaneClass
