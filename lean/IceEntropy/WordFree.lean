module

public import IceEntropy.WordCore
public import Mathlib.Topology.Instances.Matrix

/-! A trace-to-total word inequality for nonnegative transfer matrices. -/

@[expose] public section
namespace IceWord
open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diag_pow_le (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (P : PerronData A) (k : ℕ) (i : n) : (A ^ k) i i ≤ P.ρ ^ k := by
  have hn (j l : n) : 0 ≤ (A ^ k) j l := by
    induction k generalizing l with
    | zero => rw [pow_zero, Matrix.one_apply]; split <;> simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun m _ => mul_nonneg (ih m) (hA m l)
  have he : (A ^ k) *ᵥ P.r = P.ρ ^ k • P.r := by
    clear hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, P.right,
        smul_smul, pow_succ]
  apply le_of_mul_le_mul_right _ (P.r_pos i)
  calc
    _ ≤ (A ^ k *ᵥ P.r) i :=
      single_le_sum (f := fun j => (A ^ k) i j * P.r j)
        (fun j _ => mul_nonneg (hn i j) (P.r_pos j).le) (mem_univ i)
    _ = _ := by rw [he]; rfl

theorem trace_le_total_of_perron (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (P : PerronData A) (w : List Bool) (r : ℕ) :
    (A ^ (w.length * r)).trace ≤ (Fintype.card n : ℝ) * ∑ i, ∑ j, (wordMat A w ^ r) i j := by
  rw [Matrix.trace, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => (diag_pow_le A hA P _ i).trans (total_ge A hA P w r)

theorem continuous_wordMat (w : List Bool) :
    Continuous (fun A : Matrix n n ℝ => wordMat A w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
    simp only [wordMat_cons]
    cases b
    · exact continuous_id.matrix_transpose.matrix_mul ih
    · exact continuous_id.matrix_mul ih

/-- Approximate all entries by strictly positive entries, without assuming
that the limiting matrix has a strictly positive Perron vector. -/
theorem trace_le_total [Nonempty n] (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hPF : ∀ M : Matrix n n ℝ, (∀ i j, 0 < M i j) → Nonempty (PerronData M))
    (w : List Bool) (r : ℕ) :
    (A ^ (w.length * r)).trace ≤ (Fintype.card n : ℝ) * ∑ i, ∑ j, (wordMat A w ^ r) i j := by
  let B : ℝ → Matrix n n ℝ := fun ε => Matrix.of (fun i j => A i j + ε)
  have hB : Continuous B := continuous_matrix fun i j =>
    (continuous_const (y := A i j)).add continuous_id
  have h0 : B 0 = A := by ext; simp [B]
  have hL : Continuous (fun ε => (B ε ^ (w.length * r)).trace) :=
    (hB.pow _).matrix_trace
  have hR : Continuous (fun ε => (Fintype.card n : ℝ) * ∑ i, ∑ j,
      (wordMat (B ε) w ^ r) i j) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        (((continuous_wordMat w).comp hB).pow r).matrix_elem i j)
  rw [← h0]
  refine le_of_tendsto_of_tendsto (hL.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hR.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : ∀ i j, 0 < B ε i j := fun i j => add_pos_of_nonneg_of_pos (hA i j) hε
  obtain ⟨P⟩ := hPF _ hp
  exact trace_le_total_of_perron _ (fun i j => (hp i j).le) P w r

end IceWord
