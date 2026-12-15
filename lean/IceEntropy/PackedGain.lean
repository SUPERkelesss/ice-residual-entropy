module

public import IceEntropy.WindowTranslation
public import IceEntropy.TorusRates

/-! A single trace lower bound gives an extensive gain by packing
translated windows. The only size loss here is the squared footprint. -/

@[expose] public section
namespace IceEntropy.PackedGain
open WindowTranslation TorusGeometry LayerToggles Layers ColorVertex
open TorusCount TorusRates GeneralSlab
noncomputable section

variable {a b : ℕ} [NeZero a] [NeZero b]

theorem frequency (r m k : ℕ) (hk : 0 < k)
    (hm : Fintype.card (Q a b) ≤ m*k*k) :
    1 / (2 * (k : ℝ)^2) ≤ ↑(r+1 : ℕ) * (m : ℝ) / volume (Q a b) r := by
  rw [div_le_div_iff₀ (by positivity) (volume_pos _ _), one_mul]
  have h : (Fintype.card (Q a b) : ℝ) ≤ (m : ℝ)*k*k := by exact_mod_cast hm
  unfold volume
  push_cast
  calc
    _ ≤ 2 * ((m : ℝ)*k*k) * ((r : ℝ)+1) := by gcongr
    _ = _ := by ring

theorem packed_gain (A : Window (positive a b)) (r k : ℕ) (η t : ℝ) (back : Bool)
    (hT : A.T.Nonempty) (hk : A.T.card ≤ k)
    (hs : η * LocalTrace.total (localWeight w (positive a b)) (r+1) ≤
      ((A.toggle back).op * (matrix (positive a b) ^ (r+1))).trace)
    (ht : 0 < t) (htB : t*(3:ℝ)^(2*k) ≤ 1/2)
    (hg : 0 ≤ t*η-(((3:ℝ)^(2*k))^2+1/2)*t^2) :
    cubicRate (positive a b) r + (t*η-(((3:ℝ)^(2*k))^2+1/2)*t^2) / (2*(k:ℝ)^2) ≤
      hexRate (positive a b) r + Real.log 2 / (2*((r:ℝ)+1)) := by
  obtain ⟨m,z,disj,hcard⟩ := TranslatePacking.packing A.T hT
  let W := fun i => shiftWindow A (z i)
  let S : Slab (Mask (Q a b)) (Labels (Q a b)) η ((3:ℝ)^(2*k)) := {
    m := m
    r := r+1
    volume := volume (Q a b) r
    pos := volume_pos _ _
    K := localWeight w (positive a b)
    weights := LayerToggles.nonnegative _
    partition := total_pos _ _
    L := upper (positive a b) r
    upper := norm_le _ _
    s := fun i => (W i).toggle back
    f := fun i => (W i).score back
    perm := switches W disj back
    bounded := by
      intro i u v l
      apply ((W i).bounded back u v l).trans
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      rw [show (W i).T.card = A.T.card from card_shiftWindow A (z i)]
      exact Nat.mul_le_mul_left _ hk
    contact := by
      intro i
      unfold W
      rw [trace_shiftWindow]
      exact hs
  }
  have h := S.gain t ht htB
  have low : S.lowerRate = Real.log 2 + cubicRate (positive a b) r := lower_eq _ _
  have high : S.upperRate = Real.log 2 + hexRate (positive a b) r +
      Real.log 2 / (2*((r:ℝ)+1)) := upper_eq _ _
  rw [low,high] at h
  have hmk : Fintype.card (Q a b) ≤ m*k*k :=
    hcard.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)
  have hf : 1 / (2*(k:ℝ)^2) ≤ S.frequency :=
    frequency r m k ((Finset.card_pos.mpr hT).trans_le hk) hmk
  have hg' := mul_le_mul_of_nonneg_right hf hg
  rw [div_mul_eq_mul_div,one_mul] at hg'
  linarith only [hg',h]

end
end IceEntropy.PackedGain
