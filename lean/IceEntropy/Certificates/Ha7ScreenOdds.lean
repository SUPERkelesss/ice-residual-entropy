import Mathlib

namespace Ha7

/-- Empty-pattern probability decreases as exterior marks are added.
The product lattice separates the sites of the window from its exterior. -/
theorem emptyAntitone {I O : Type*} [Fintype I] [Lattice I] [OrderBot I] [Lattice O]
    (w : I × O → ℝ) (pos : ∀ x, 0 < w x)
    (supermod : ∀ a b, w a * w b ≤ w (a ⊓ b) * w (a ⊔ b))
    {u v : O} (huv : u ≤ v) :
    w (⊥, v) / (∑ i : I, w (i, v)) ≤ w (⊥, u) / (∑ i : I, w (i, u)) := by
  have positive (o : O) : 0 < ∑ i : I, w (i, o) :=
    Finset.sum_pos (fun i _ => pos _) Finset.univ_nonempty
  apply (div_le_div_iff₀ (positive v) (positive u)).mpr
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := supermod ((⊥ : I), v) (i, u)
  simpa [Prod.inf_def, Prod.sup_def, inf_eq_right.mpr huv, sup_eq_left.mpr huv] using h

/-- The screened event has fixed odds 1/32 against an empty window.
Complement symmetry and the two finite endpoint counts enter as hypotheses. -/
theorem lossEndpoints {I O : Type*} [Fintype I] [Lattice I] [OrderBot I]
    [Lattice O] [BoundedOrder O] (w : I × O → ℝ) (pos : ∀ x, 0 < w x)
    (supermod : ∀ a b, w a * w b ≤ w (a ⊓ b) * w (a ⊔ b))
    (s : I) (odds : ∀ o, 32 * w (s, o) = w (⊥, o))
    (lo hi : ℝ)
    (full : w (⊥, ⊤) / (∑ i : I, w (i, ⊤)) = lo)
    (empty : w (⊥, ⊥) / (∑ i : I, w (i, ⊥)) = hi)
    (o : O) :
    lo / 64 ≤ (w (s, o) / (∑ i : I, w (i, o))) / 2 ∧
    (w (s, o) / (∑ i : I, w (i, o))) / 2 ≤ hi / 64 := by
  have loBound := emptyAntitone w pos supermod (u := o) (v := ⊤) le_top
  have hiBound := emptyAntitone w pos supermod (u := ⊥) (v := o) bot_le
  rw [full] at loBound
  rw [empty] at hiBound
  rw [← odds o, mul_div_assoc] at loBound hiBound
  constructor <;> linarith

/-- Iteration allows the loss of the next box to depend on all earlier penalties. -/
theorem retainedMass (Z : ℕ → ℝ) (a b : ℝ) (m : ℕ)
    (hb : b ≤ 1) (ha : a ≤ 1)
    (step : ∀ i < m, (1-b) * Z i ≤ Z (i+1) ∧ Z (i+1) ≤ (1-a) * Z i) :
    (1-b)^m * Z 0 ≤ Z m ∧ Z m ≤ (1-a)^m * Z 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have last := step m (Nat.lt_succ_self m)
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left prev.1 (sub_nonneg.mpr hb)).trans last.1,
      last.2.trans (mul_le_mul_of_nonneg_left prev.2 (sub_nonneg.mpr ha))⟩

/-- Arithmetic from the raw hexagonal box count, before applying its penalty. -/
theorem physicalEndpoints :
    let H : ℚ := 25164609010046970708171810895036416
    let a := 2^40 / (64*H)
    let b := 2^72 / (64*H)
    a = 1 / 1464773028276800801289024 ∧
    b = 67108864 / 22887078566825012520141 ∧
    b = 2^32 * a ∧ (30000000000 : ℚ) / (2*3^72) < a := by
  norm_num

end Ha7
