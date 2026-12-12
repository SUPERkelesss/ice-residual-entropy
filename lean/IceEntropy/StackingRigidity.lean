import IceEntropy.WordUpper

/-! The dyadic matrix bound in section 9 of the stacking rigidity note.
The transverse limit and the graphical estimates are separate arguments. -/

open Matrix
open scoped Matrix.Norms.L2Operator NNReal ENNReal

namespace IceEntropy.StackingRigidity

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem cyclic_radius (X Y : Matrix n n ℂ) :
    spectralRadius ℂ (X * Y) = spectralRadius ℂ (Y * X) := by
  unfold spectralRadius
  rw [quasispectrum.mul_comm]

theorem gram_step (X Y : Matrix n n ℂ) :
    ‖X * Y‖₊ ^ 2 ≤ ‖(Xᴴ * X) * (Y * Yᴴ)‖₊ := by
  have h : spectralRadius ℂ ((X * Y) * (X * Y)ᴴ) =
      spectralRadius ℂ ((Xᴴ * X) * (Y * Yᴴ)) := by
    rw [Matrix.conjTranspose_mul, ← mul_assoc,
      cyclic_radius (X * Y * Yᴴ) Xᴴ]
    simp only [mul_assoc]
  rw [IceWord.spectralRadius_mul_conjTranspose] at h
  have b := h.le.trans (spectralRadius_le_nnNorm (𝕜 := ℂ) ((Xᴴ * X) * (Y * Yᴴ)))
  exact_mod_cast b

/-- For m = 2^j, the right side squared is at most tr(A^(2m) B^(2m))
by the Frobenius norm bound, with A = K Kᴴ and B = Kᴴ K. -/
theorem dyadic_gram (K : Matrix n n ℂ) (j : ℕ) :
    ‖K * K‖₊ ^ (2 * 2^j) ≤ ‖(Kᴴ * K) ^ (2^j) * (K * Kᴴ) ^ (2^j)‖₊ := by
  induction j with
  | zero => simpa using gram_step K K
  | succ j ih =>
    have h := gram_step ((Kᴴ * K) ^ (2^j)) ((K * Kᴴ) ^ (2^j))
    simp only [Matrix.conjTranspose_pow, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at h
    rw [pow_succ, ← Nat.mul_assoc, pow_mul, pow_mul (Kᴴ * K), pow_mul (K * Kᴴ)]
    exact (pow_le_pow_left' ih 2).trans (by simpa only [sq] using h)

end IceEntropy.StackingRigidity
