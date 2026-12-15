module

public import IceEntropy.WordComparison
public import IceEntropy.TorusRates

/-! The cubic comparison costs two mask dimensions. The upper estimate
costs one more. Divide by the full volume of the repeated word. -/

@[expose] public section
namespace IceEntropy.WordRates
open Layers TorusCount TorusRates ColorVertex Real
noncomputable section

def height (v : List Bool) (r : ℕ) := (true::v).length * (r+1) - 1

theorem height_succ (v : List Bool) (r : ℕ) :
    height v r + 1 = (true::v).length * (r+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (by simp) (Nat.succ_pos _))

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (d : Offsets Q) (v : List Bool) (r : ℕ)

def block := IceWord.wordMat (matrix d) (true::v) ^ (r+1)

theorem comparison :
    LocalTrace.total (localWeight w d) (height v r + 1) ≤
      (2 : ℝ) ^ (2 * Fintype.card Q) * (block d v r).trace := by
  rw [height_succ]
  exact WordComparison.compare d (true::v) (r+1)

theorem block_pos : 0 < (block d v r).trace :=
  pos_of_mul_pos_right ((total_pos d (height v r)).trans_le (comparison d v r))
    (by positivity)

variable [Nonempty Q]

theorem normalize (k : ℕ) (g : ℝ) (hk : 0 < k)
    (raw : log (block d v r).trace + ↑(r+1 : ℕ) * (Fintype.card Q : ℝ) * g / (k : ℝ)^2 ≤
      log (Fintype.card (Mask Q)) + ↑(r+1 : ℕ) * ↑(true::v).length * upper d r) :
    cubicRate d (height v r) + g/(2*(k : ℝ)^2*↑(true::v).length) ≤
      hexRate d r + 3*log 2/(2*((r : ℝ)+1)*↑(true::v).length) := by
  have h := log_le_log (total_pos d (height v r)) (comparison d v r)
  rw [log_mul (by positivity) (block_pos d v r).ne',log_pow] at h
  rw [show Fintype.card (Mask Q) = 2 ^ Fintype.card Q by simp [Mask],
    Nat.cast_pow,log_pow,upper] at raw
  have hv := volume_pos Q (height v r)
  have he := (div_eq_iff hv.ne').mp (lower_eq d (height v r))
  rw [he] at h
  have ev : volume Q (height v r) =
      2 * (Fintype.card Q : ℝ) * (↑(true::v).length * ((r : ℝ)+1)) := by
    unfold volume
    rw [← Nat.cast_add_one, height_succ, Nat.cast_mul, Nat.cast_add_one]
  have len : 0 < ((true::v).length : ℝ) := Nat.cast_pos.mpr (by simp)
  have gain : volume Q (height v r) * (g/(2*(k : ℝ)^2*↑(true::v).length)) =
      ((r : ℝ)+1) * (Fintype.card Q : ℝ) * g / (k : ℝ)^2 := by
    rw [ev]
    field_simp
  have err : volume Q (height v r) * (3*log 2/(2*((r : ℝ)+1)*↑(true::v).length)) =
      3 * (Fintype.card Q : ℝ) * log 2 := by
    rw [ev]
    field_simp
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [mul_add, mul_add, gain, err, ev]
  rw [ev] at h
  push_cast at h raw
  linarith only [h, raw]

end
end IceEntropy.WordRates
