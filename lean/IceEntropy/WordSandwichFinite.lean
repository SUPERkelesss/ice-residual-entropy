module

public import IceEntropy.WordRates
public import IceEntropy.WordTranslation

/-! Finite word rates between the cubic and alternating rates, including
the two distinct boundary errors in the common volume normalization. -/

@[expose] public section
namespace IceEntropy.WordSandwichFinite
open Layers TorusCount TorusRates WordRates Real
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (d : Offsets Q) (v : List Bool) (r : ℕ)

def rate := log (block d v r).trace / volume Q (height v r) - log 2

variable [Nonempty Q]

theorem raw_upper :
    log (block d v r).trace ≤ log (Fintype.card (Mask Q)) +
      ↑(r+1 : ℕ) * ↑(true::v).length * upper d r := by
  have hnorm : ‖block d v r‖ ≤ (exp (upper d r) ^ (true::v).length) ^ (r+1) := by
    unfold block
    apply (norm_pow_le _ _).trans
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (WordTranslation.norm_wordMat_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le d r) _)
  rw [← exp_nat_mul,← exp_nat_mul,← mul_assoc] at hnorm
  have h := (SeamPressure.trace_le (block d v r)).trans
    (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  have hl := log_le_log (block_pos d v r) h
  rwa [log_mul (by positivity) (exp_pos _).ne', log_exp] at hl

theorem sandwich :
    cubicRate d (height v r) - log 2 / (((r : ℝ)+1)*↑(true::v).length) ≤ rate d v r ∧
    rate d v r ≤ hexRate d r + log 2 / (2*((r : ℝ)+1)*↑(true::v).length) := by
  have hv := volume_pos Q (height v r)
  have ev : volume Q (height v r) =
      2 * (Fintype.card Q : ℝ) * (↑(true::v).length * ((r : ℝ)+1)) := by
    unfold volume
    rw [← Nat.cast_add_one, height_succ, Nat.cast_mul, Nat.cast_add_one]
  have len : 0 < ((true::v).length : ℝ) := Nat.cast_pos.mpr (by simp)
  have hr : volume Q (height v r) * rate d v r =
      log (block d v r).trace - volume Q (height v r) * log 2 := by
    rw [rate,mul_sub,mul_div_cancel₀ _ hv.ne']
  constructor
  · have h := log_le_log (total_pos d (height v r)) (comparison d v r)
    rw [log_mul (by positivity) (block_pos d v r).ne', log_pow,
      (div_eq_iff hv.ne').mp (lower_eq d (height v r))] at h
    push_cast at h
    have he : volume Q (height v r) * (log 2 / (((r : ℝ)+1)*↑(true::v).length)) =
        2 * (Fintype.card Q : ℝ) * log 2 := by
      rw [ev]
      field_simp
    apply (mul_le_mul_iff_right₀ hv).mp
    rw [mul_sub,he,hr]
    linarith only [h]
  · have h := raw_upper d v r
    rw [show Fintype.card (Mask Q) = 2 ^ Fintype.card Q by simp [Mask],
      Nat.cast_pow,log_pow,upper] at h
    push_cast at h
    have he : volume Q (height v r) * (log 2 / (2*((r : ℝ)+1)*↑(true::v).length)) =
        (Fintype.card Q : ℝ) * log 2 := by
      rw [ev]
      field_simp
    apply (mul_le_mul_iff_right₀ hv).mp
    rw [mul_add,he,hr,ev]
    linarith only [h]

end
end IceEntropy.WordSandwichFinite
