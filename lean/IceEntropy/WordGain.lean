module

public import IceEntropy.TailSheet
public import IceEntropy.WordTranslation
public import IceEntropy.TorusRates

/-! A marked positive sheet followed by any word of unmarked sheets.
The estimate is in raw log units, before normalization by the volume. -/

@[expose] public section
namespace IceEntropy.WordGain
open WindowTranslation TorusGeometry LayerToggles Layers ColorVertex
open TorusCount TorusRates GeneralSlab IceWord TracePaths
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {a b : ℕ} [NeZero a] [NeZero b]

theorem word_gain (A : Window (positive a b)) (v : List Bool) (r k : ℕ)
    (η t : ℝ) (back : Bool) (hT : A.T.Nonempty) (hk : A.T.card ≤ k)
    (hp : 0 < (wordMat (matrix (positive a b)) (true::v) ^ (r+1)).trace)
    (hs : η * (wordMat (matrix (positive a b)) (true::v) ^ (r+1)).trace ≤
      ((A.toggle back).op * (wordMat (matrix (positive a b)) (true::v) ^ (r+1))).trace)
    (ht : 0 < t) (htB : t*(3:ℝ)^(2*k) ≤ 1/2)
    (hg : 0 ≤ t*η-(((3:ℝ)^(2*k))^2+1/2)*t^2) :
    Real.log (wordMat (matrix (positive a b)) (true::v) ^ (r+1)).trace +
      ↑(r+1 : ℕ) * (Fintype.card (Q a b) : ℝ) *
        (t*η-(((3:ℝ)^(2*k))^2+1/2)*t^2) / (k:ℝ)^2 ≤
      Real.log (Fintype.card (Mask (Q a b))) +
        ↑(r+1 : ℕ) * ↑(true::v).length * upper (positive a b) r := by
  obtain ⟨m,z,disj,hcard⟩ := TranslatePacking.packing A.T hT
  let W := fun i => shiftWindow A (z i)
  let Y := wordMat (matrix (positive a b)) v
  let K := TailSheet.K (positive a b) Y
  have eq : transfer K = wordMat (matrix (positive a b)) (true::v) := by
    rw [wordMat_cons,TailSheet.transfer_eq]
    rfl
  have hy : ∀ u w', 0 ≤ Y u w' := by
    apply wordMat_nonneg
    intro u w'
    exact Finset.sum_nonneg fun l _ => LayerToggles.nonnegative _ u w' l
  let S : Slab (Mask (Q a b)) (Labels (Q a b) × Mask (Q a b)) η ((3:ℝ)^(2*k)) := {
    m := m
    r := r+1
    volume := 1
    pos := zero_lt_one
    K := K
    weights := TailSheet.nonnegative _ _ hy
    partition := by rw [LocalTrace.total,eq]; exact hp
    L := ↑(true::v).length * upper (positive a b) r
    upper := by
      rw [eq,Real.exp_nat_mul]
      exact (WordTranslation.norm_wordMat_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (TorusRates.norm_le _ _) _)
    s := fun i => (W i).toggle back
    f := fun i u _ l => (W i).score back u l.2 l.1
    perm := TailSheet.localData _ _ W disj back
    bounded := by
      intro i u _ l
      apply ((W i).bounded back u l.2 l.1).trans
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      rw [show (W i).T.card = A.T.card from card_shiftWindow A (z i)]
      exact Nat.mul_le_mul_left _ hk
    contact := by
      intro i
      unfold W
      rw [LocalTrace.total,eq,WordTranslation.trace_shiftWindow]
      exact hs
  }
  have h := S.gain t ht htB
  simp only [Slab.lowerRate,Slab.frequency,Slab.upperRate,S,LocalTrace.total,eq,div_one] at h
  have hmk : Fintype.card (Q a b) ≤ m*k*k :=
    hcard.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)
  have hkp : 0 < k := (Finset.card_pos.mpr hT).trans_le hk
  have hf : (Fintype.card (Q a b) : ℝ) / (k:ℝ)^2 ≤ m := by
    rw [div_le_iff₀ (by positivity),pow_two,← mul_assoc]
    exact_mod_cast hmk
  have hfreq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (r+1))) hg
  rw [← mul_div_assoc,div_mul_eq_mul_div] at hfreq
  rw [mul_assoc (↑(r+1 : ℕ) : ℝ) (↑(true::v).length : ℝ)]
  exact (add_le_add_right hfreq _).trans h

end
end IceEntropy.WordGain
