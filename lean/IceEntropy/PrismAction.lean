module

public import IceEntropy.PrismRate

/-! Upper and lower estimates in the raw coordinates of a prescribed
stack. The same exterior is used for both signs of the comparison. -/

@[expose] public section
namespace IceEntropy.Prism
open Grid3 OpenRouting OpenSheets Layers FiniteRigidity Finset SurfaceBlocks
open PairGraph (domain Tilt entropy vol bulkP blockMean)
noncomputable section
variable {n u d R T : ℕ} {σ : ℕ → Bool} {l : Fin (u+1) → Offsets (Side n)} {ε : ℝ}

def face (l : Fin (u+1) → Offsets (Side n)) (W : ℕ) (g : Side n → ℝ) :=
  action (graph l) (seam u n W) (stubs u n W) (lift u g)

def bill (H W : ℕ) (B : ℕ → Raw → Tilt) := total H W (fun k p => charge (B k p))

namespace Frame
variable (h : Frame σ (T*width d) (R*width d) l) (reg : Regular σ d)
  (ht : 0 < T) (hd : 0 < d) (good : GoodSize d ε)

include h reg ht hd good in
theorem upper (g : Side n → ℝ) :
    ∃ A B, Valid σ (T*width d) (R*width d) A ∧ Averaged σ T R d A B ∧
      face l (R*width d) g ≤ reward (R*width d) (g ∘ reduce n) A -
        bill (T*width d) (R*width d) B + volume (T*width d) (R*width d) * (rimFrac d+ε) := by
  obtain ⟨F,hf,hj,b⟩ := (h.pack reg).upper hd good (h.covers reg ht)
    (exposed l _) (lift u g)
  obtain ⟨B,hb⟩ := spread σ (fun i => blockMean (F i)) d
  refine ⟨h.read reg F,B,h.valid reg F hf hj,?_,?_⟩
  · intro i x
    rw [hb]
    funext j
    simp_rw [h.read_at]
    rfl
  have fee : bill (T*width d) (R*width d) B =
      ∑ i, vol d * (bulkP 0 - entropy (blockMean (F i))) := by
    rw [bill,total_tiles σ]
    simp only [hb,charge,sum_const,card_univ,Fintype.card_coe,vol,nsmul_eq_mul]
  rw [h.read_reward reg F,volume_eq] at b
  rw [fee]
  exact b

include h reg ht hd good in
theorem lower (g : Side n → ℝ) {A : Rows} (a : Supported σ (T*width d) (R*width d) A)
    {f : ℕ → Raw → ℝ} (earn : Earns σ T R d A f) :
    reward (R*width d) (g ∘ reduce n) A - total (T*width d) (R*width d) f -
      volume (T*width d) (R*width d) * (rimFrac d+ε) ≤ face l (R*width d) g := by
  have b := (h.pack reg).lower hd good (h.covers reg ht) (exposed l _) (lift u g)
    (a.sealed reg h) (earn.rate a reg)
  rw [h.read_reward reg,volume_eq] at b
  have e : reward (R*width d) (g ∘ reduce n) A =
      ∑ p ∈ square (R*width d), g (reduce n p) * bottom (h.read reg (fill σ A)) p := by
    refine sum_congr rfl fun p hp => congrArg (g (reduce n p) * ·) ?_
    rw [bottom,bottom,read,add_sub_cancel_right]
    exact (a.retrieve reg h 0 p (mem_product.mpr ⟨mem_range.mpr
      (Nat.mul_pos ht (Nat.succ_pos _)), hp⟩) true 3).symm
  rw [e,total_tiles σ]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,vol,nsmul_eq_mul,
    sub_sub_cancel] at b
  exact b

end Frame
end
end IceEntropy.Prism
