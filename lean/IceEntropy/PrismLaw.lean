module

public import IceEntropy.OpenSubmod
public import IceEntropy.PrismPeriodic

/-! A common finite log moment for every potential, divided by
the number of interior periods. Both estimates use the same graph. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology SurfaceBlocks OpenRouting
open PairGraph (Tilt)
noncomputable section

def rawFace (σ : ℕ → Bool) (H W : ℕ) (g : Raw → ℝ) : ℝ :=
  if h : 0 < H then face (has_frame σ h W).choose_spec.choose W (expand W g) else 0

def law (σ : ℕ → Bool) (H P m : ℕ) (g : Raw → ℝ) :=
  rawFace σ H (side m*P) g / count m

variable {T R d H P m : ℕ} {σ : ℕ → Bool} {g : Raw → ℝ} {G ε : ℝ}

theorem law_submod (σ : ℕ → Bool) (H P : ℕ) (hm : 0 < m) (f g : Raw → ℝ) :
    law σ H P m (f ⊓ g) + law σ H P m (f ⊔ g) ≤ law σ H P m f + law σ H P m g := by
  unfold law rawFace
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (count_pos hm).le
  split
  · exact face_submod _ _ _ _
  exact le_rfl

private theorem split_cost (hm : 0 < m) {x y : ℝ}
    (h : x ≤ count m*y + loss m P H G + volume H (side m*P)*ε) :
    x/count m ≤ y + overhead m P H G ε / 2 := by
  have a := count_pos hm
  rw [overhead]
  field_simp
  linarith only [h]

theorem law_upper (ht : 0 < T) (hd : 0 < d) (good : GoodSize d ε) (reg : Regular σ d)
    (hg : Cycle (R*width d) g) (bg : ∀ p, |g p| ≤ G) (hm : 0 < m) :
    ∃ A B, Valid σ (T*width d) (side m*(R*width d)) A ∧ Averaged σ T (side m*R) d A B ∧
      law σ (T*width d) (R*width d) m g ≤
        score (T*width d) (R*width d) g (foldRows (R*width d) m A)
          (penalty (foldMeans (R*width d) m B)) +
            overhead m (R*width d) (T*width d) G (rimFrac d+ε) / 2 := by
  have hh := Nat.mul_pos ht (Nat.succ_pos (2*d))
  let h := (has_frame σ hh (side m*R*width d)).choose_spec.choose_spec
  obtain ⟨A,B,a,b,e⟩ := h.upper reg ht hd good (expand _ g)
  rw [reward_expand h.room] at e
  have old := a
  rw [Nat.mul_assoc] at a
  have s := upper_square (B := B) hh hm hg bg a
    (fun k hk p hx => b.mem old hk (by rw [Nat.mul_assoc]; exact hx))
  refine ⟨A,B,a,b,?_⟩
  rw [law]
  apply split_cost hm
  rw [rawFace,dite_eq_left hh,← Nat.mul_assoc (side m)]
  rw [← Nat.mul_assoc (side m)] at s
  exact e.trans (add_le_add_left s _)

theorem law_lower (ht : 0 < T) (hr : 0 < R) (hd : 0 < d) (good : GoodSize d ε)
    (reg : Regular σ d) (hg : Cycle (R*width d) g) (bg : ∀ p, |g p| ≤ G)
    {A : Rows} {f : ℕ → Raw → ℝ} (a : Trial σ (T*width d) (R*width d) A)
    (earn : Earns σ T R d A f) (per : ∀ k < T*width d, Cycle (R*width d) (f k)) :
    ∀ᶠ m in atTop, score (T*width d) (R*width d) g A f ≤ law σ (T*width d) (R*width d) m g +
      overhead m (R*width d) (T*width d) G (rimFrac d+ε) / 2 := by
  filter_upwards [eventually_gt_atTop 0,a.recover hr ht earn per hg bg] with m hm t
  obtain ⟨Z,z,r,u⟩ := t
  have hh := Nat.mul_pos ht (Nat.succ_pos (2*d))
  let h := (has_frame σ hh (side m*R*width d)).choose_spec.choose_spec
  have l := h.lower reg ht hd good (expand _ g) z r
  rw [reward_expand h.room] at l
  rw [law,overhead,div_right_comm _ (count m),← add_div,le_div_iff₀ (count_pos hm),
    rawFace,dite_eq_left hh,← Nat.mul_assoc (side m)]
  unfold score at u ⊢
  linarith only [l,u]

end
end IceEntropy.Prism
