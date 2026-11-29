import Mathlib

namespace Ha9

variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]

/-- One site contributes a minus sign exactly when it is marked and defective. -/
def character (defective : Prop) [Decidable defective] (marked : Bool) : ℚ :=
  if marked then (if defective then -1 else 1) else 1

/-- Orthogonality on the sites outside D. A sign supported on D survives
with all outside masks contributing 1; any outside defect cancels its sum. -/
theorem project (D S : Finset V) :
    (∑ b : (↑Dᶜ : Type _) → Bool, ∏ v : (↑Dᶜ : Type _), character (v.1 ∈ S) (b v)) =
    if S ⊆ D then (2 : ℚ)^Dᶜ.card else 0 := by
  classical
  rw [← Fintype.prod_sum]
  by_cases h : S ⊆ D
  · rw [ite_eq_left h]
    have ht (v : (↑Dᶜ : Type _)) : ∑ c : Bool, character (v.1 ∈ S) c = 2 := by
      have hv : v.1 ∉ S := fun hs => (Finset.mem_compl.mp v.2) (h hs)
      simp [character, hv]
    simp_rw [ht]
    simp
  · rw [ite_eq_right h]
    obtain ⟨v, hs, hd⟩ := Finset.not_subset.mp h
    apply Finset.prod_eq_zero (i := (⟨v, Finset.mem_compl.mpr hd⟩ : (↑Dᶜ : Type _)))
      (Finset.mem_univ _)
    simp [character, hs]

/-- Number of orientations with exactly the specified source/sink set. -/
def exactCount (defect : X → Finset V) (S : Finset V) : ℚ :=
  ∑ x, if defect x = S then 1 else 0

def allowedCount (defect : X → Finset V) (D : Finset V) : ℚ :=
  ∑ S ∈ D.powerset, exactCount defect S

omit [Fintype V] in
theorem groupDefects (defect : X → Finset V) (D : Finset V) :
    allowedCount defect D = ∑ x, if defect x ⊆ D then 1 else 0 := by
  classical
  unfold allowedCount exactCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Finset.mem_powerset]

/-- Sum over mark masks fixed empty on D, with the full inverse Walsh factor
2^(-|V|). Dividing by the number of ice orientations gives the wall probability
when the graph's mark law has these Walsh coefficients. -/
theorem walshWall (defect : X → Finset V) (D : Finset V) :
    (∑ b : (↑Dᶜ : Type _) → Bool, ∑ x, ∏ v : (↑Dᶜ : Type _),
      character (v.1 ∈ defect x) (b v)) / (2 : ℚ)^Fintype.card V =
    allowedCount defect D / (2 : ℚ)^D.card := by
  classical
  rw [Finset.sum_comm]
  simp_rw [project]
  rw [groupDefects, ← D.card_compl_add_card, pow_add]
  have per (x : X) : (if defect x ⊆ D then (2 : ℚ)^Dᶜ.card else 0) =
      (if defect x ⊆ D then (1 : ℚ) else 0) * 2^Dᶜ.card := by
    split <;> simp
  simp_rw [per]
  rw [← Finset.sum_mul]
  field_simp

def wallProbability (defect : X → Finset V) (D : Finset V) : ℚ :=
  allowedCount defect D / ((2 : ℚ)^D.card * exactCount defect ∅)

omit [Fintype V] in
/-- Conditioning on an existing empty wall leaves the full defect sum on it
in the denominator. The common power of two only counts newly fixed sites. -/
theorem conditional (d : X → Finset V) (E O : Finset V) (dis : Disjoint E O)
    (hi : exactCount d ∅ ≠ 0) (he : allowedCount d E ≠ 0) :
    wallProbability d (E ∪ O) / wallProbability d E =
      allowedCount d (E ∪ O) / ((2 : ℚ)^O.card * allowedCount d E) := by
  unfold wallProbability
  rw [Finset.card_union_of_disjoint dis, pow_add]
  field_simp

omit [Fintype V] in
/-- Relative probabilities when one outer wall E is already empty. Shared
wall size factors and the two baseline ice counts cancel. O can overlap E. -/
theorem relativeConditional {Y : Type*} [Fintype Y]
    (h : X → Finset V) (c : Y → Finset V) (E O : Finset V)
    (hi : exactCount h ∅ ≠ 0) (ci : exactCount c ∅ ≠ 0)
    (he : allowedCount h E ≠ 0) (ce : allowedCount c E ≠ 0)
    (ht : allowedCount h (E ∪ O) ≠ 0) :
    (wallProbability c (E ∪ O) / wallProbability c E) /
    (wallProbability h (E ∪ O) / wallProbability h E) =
    allowedCount c (E ∪ O) * allowedCount h E /
      (allowedCount c E * allowedCount h (E ∪ O)) := by
  unfold wallProbability
  field_simp

end Ha9
