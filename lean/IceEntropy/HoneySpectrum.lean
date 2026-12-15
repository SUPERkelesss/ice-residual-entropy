module

public import IceEntropy.HoneyFourier
public import IceEntropy.HoneyLine
public import IceEntropy.BinetPeak

@[expose] public section
namespace IceEntropy.Honey
open Minors Matrix Finset
noncomputable section

variable (n : ℕ) [NeZero n] (a b : ℝ)

def spectrum := peak (eigen a b (wave n))

theorem step_fourier :
    step a b * fourier n = fourier n * Matrix.diagonal (eigen a b (wave n)) := by
  ext i j : 1
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [step, Matrix.of_apply, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, advance, eigen]
  ring

theorem spectrum_bound (x : Mask n → ℂ) :
    mass (lift (step a b) *ᵥ x) ≤ (spectrum n a b)^2 * mass x :=
  peak_bound _ _ _ (unitary n) (step_fourier n a b) x

theorem spectrum_witness : ∃ (z : ℂ) (x : Mask n → ℂ),
    ‖z‖ = spectrum n a b ∧ x ≠ 0 ∧ lift (step a b) *ᵥ x = z • x :=
  peak_witness _ _ _ (unitary n) (step_fourier n a b)

omit [NeZero n] in
theorem spectrum_one : 1 ≤ spectrum n a b := by
  unfold spectrum peak
  apply one_le_prod₀
  exact fun _ _ => le_max_left _ _

end
end IceEntropy.Honey
