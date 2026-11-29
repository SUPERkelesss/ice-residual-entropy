import Mathlib

namespace Ha11

/-- Traversal of a paired circuit: a twisted edge interchanges its two sheets. -/
def traverse (s : Bool) : List Bool → Bool
  | [] => s
  | b :: bs => traverse (s ^^ b) bs

theorem traverse_parity (s : Bool) (edges : List Bool) :
    traverse s edges = (s ^^ traverse false edges) := by
  induction edges generalizing s with
  | nil => cases s <;> rfl
  | cons b bs ih =>
    simp only [traverse, ih (s ^^ b), ih (false ^^ b)]
    cases s <;> cases b <;> simp

theorem closes_iff (s : Bool) (edges : List Bool) :
    traverse s edges = s ↔ traverse false edges = false := by
  rw [traverse_parity s edges]
  cases s <;> cases traverse false edges <;> decide

/-- One chosen initial sheet/orientation on each loop determines its
entire lifted assignment, by traversal. Count the self-consistent choices. -/
def consistent {k : ℕ} (loops : Fin k → List Bool) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun state => ∀ i, traverse (state i) (loops i) = state i)

theorem consistentCount {k : ℕ} (loops : Fin k → List Bool) :
    (consistent loops).card =
      if ∀ i, traverse false (loops i) = false then 2^k else 0 := by
  by_cases ok : ∀ i, traverse false (loops i) = false
  · simp [consistent, closes_iff, ok]
  · simp [consistent, closes_iff, ok]

/-- All circuit decompositions of the disagreements are counted with
their positive multiplicity correction (e.g. 1/2 for each four-edge
disagreement vertex). Identical-edge orientations are part of the index. -/
theorem weightedCover {F : Type*} [Fintype F] (k : F → ℕ)
    (loops : (f : F) → Fin (k f) → List Bool) (weight : F → ℚ) :
    (∑ f, weight f * ((consistent (loops f)).card : ℚ)) =
      ∑ f, if ∀ i, traverse false (loops f i) = false
        then weight f * 2^(k f) else 0 := by
  apply Finset.sum_congr rfl
  intro f _
  rw [consistentCount]
  by_cases ok : ∀ i, traverse false (loops f i) = false <;> simp [ok]

/-- After identifying physical base-pair and cover counts with the
loop masses, their ratio is precisely the full weighted event probability. -/
theorem coverProbability {F : Type*} [Fintype F] (k : F → ℕ)
    (loops : (f : F) → Fin (k f) → List Bool) (weight : F → ℚ)
    (base cover : ℚ) (base_count : base^2 = ∑ f, weight f * 2^(k f))
    (cover_count : cover = ∑ f, weight f * ((consistent (loops f)).card : ℚ)) :
    cover / base^2 =
      (∑ f, if ∀ i, traverse false (loops f i) = false
        then weight f * 2^(k f) else 0) / (∑ f, weight f * 2^(k f)) := by
  rw [base_count, cover_count, weightedCover]

/-- A two-lift changes the log relative ratio by the ratio of the
two normalized all-even probabilities. The square counts both parent copies. -/
theorem relativeLog (h c h' c' ph pc : ℝ)
    (h0 : 0 < h) (c0 : 0 < c) (ph0 : 0 < ph) (pc0 : 0 < pc)
    (hh : h' = h^2 * ph) (hc : c' = c^2 * pc) :
    Real.log (h'/c') = 2 * Real.log (h/c) + Real.log (ph/pc) := by
  have eq : h'/c' = (h/c)^2 * (ph/pc) := by rw [hh, hc]; ring
  rw [eq, Real.log_mul (pow_ne_zero _ (div_pos h0 c0).ne') (div_pos ph0 pc0).ne',
      Real.log_pow]
  norm_num

/-- In two independent ice configurations the seam bits have distribution
mass / total. A collision on all k seam bits ensures every disagreement
circuit avoids the twists. This lower bound allows any correlations. -/
theorem seamCollision (k : ℕ) (mass : (Fin k → Bool) → ℚ) :
    (∑ s, mass s)^2 ≤ (2 : ℚ)^k * ∑ s, (mass s)^2 := by
  simpa using (sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := mass))

/-- Finite signed expansion with exact weights, prior to passing to any
limit along synchronized transverse sections. -/
theorem signedBudget (g defect : ℕ → ℝ)
    (step : ∀ n, g (n+1) = 2*g n + defect n) (n : ℕ) :
    g n / 2^n = g 0 + ∑ j ∈ Finset.range n, defect j / 2^(j+1) := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, step j, pow_succ]
    field_simp

end Ha11
