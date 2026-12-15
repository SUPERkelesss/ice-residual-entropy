module

public import IceEntropy.PrismTaper

/-! Exact discrete divergence correction of the lateral cutoff.
The vertical error is a sum from the current layer to the top.
It cancels from the V equation and telescopes in the U equation. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter
open PairGraph (domain Tilt)
noncomputable section

structure Trial (σ : ℕ → Bool) (H P : ℕ) (A : Rows) : Prop where
  ok : ∀ k p b, A k p b ∈ domain
  cycle : ∀ k, Cycle P (A k)
  hor : ∀ k p (j : Fin 3), A k p false j.castSucc = A k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k p, A k p false 3 = A (k+1) p true 3
  end_eq : ∀ k ≥ H, ∀ p b j, A k p b j = 1/2
  margin : ∃ δ > 0, ∀ k p b j, |A k p b j - 1/2| ≤ 1/2-δ

def incomingChange (σ : ℕ → Bool) (A : Rows) (χ : Raw → ℝ) (k : ℕ) (p : Raw) (j : Fin 3) :=
  (χ p - χ (p-hop (σ k) j)) * (A k p true j.castSucc - 1/2)

def adjust (σ : ℕ → Bool) (H : ℕ) (A : Rows) (χ : Raw → ℝ) (k : ℕ) (p : Raw) :=
  ∑ i ∈ Ico k H, (incomingChange σ A χ i p 1 + incomingChange σ A χ i p 2)

def shrink (w x : ℝ) := 1/2 + w*(x-1/2)

def cut (σ : ℕ → Bool) (H : ℕ) (A : Rows) (χ : Raw → ℝ) : Rows := fun k p b =>
  let w (j : Fin 3) := if b then χ (p-hop (σ k) j) else χ p
  ![shrink (χ p) (A k p b 0) - adjust σ H A χ (k+1) p,
    shrink (w 1) (A k p b 1),shrink (w 2) (A k p b 2),
    shrink (χ p) (A k p b 3) + adjust σ H A χ (if b then k else k+1) p]

variable {H P W : ℕ} {S : Finset Raw} {η : ℝ} {σ : ℕ → Bool}
  {A : Rows} {χ : Raw → ℝ}

theorem adjust_zero {p : Raw} (e : ∀ q, Adj p q → χ q = χ p) (k : ℕ) :
    adjust σ H A χ k p = 0 := by
  apply sum_eq_zero
  intro i _
  simp only [incomingChange,e _ (adj_prev _ _ _),sub_self,zero_mul,add_zero]

theorem cut_const {p : Raw} {c : ℝ} (e : ∀ q, Adj p q → χ q = c) (k : ℕ) (b j) :
    cut σ H A χ k p b j = shrink c (A k p b j) := by
  have a : ∀ q, Adj p q → χ q = χ p := fun q h => (e q h).trans (e p (adj_self p)).symm
  cases b <;> fin_cases j <;>
    simp [cut,adjust_zero a,e _ (adj_prev _ _ _),e _ (adj_self p)]

namespace Trial
variable (a : Trial σ H P A)
include a

theorem adjust_step (χ : Raw → ℝ) (k : ℕ) (p : Raw) :
    adjust σ H A χ k p = incomingChange σ A χ k p 1 +
      incomingChange σ A χ k p 2 + adjust σ H A χ (k+1) p := by
  unfold adjust
  by_cases h : k < H
  · have e : Ico k H = insert k (Ico (k+1) H) := by ext; simp; omega
    rw [e,sum_insert (by simp)]
  simp [Ico_eq_empty_of_le (le_of_not_gt h),Ico_eq_empty_of_le (by omega : H ≤ k+1),
    incomingChange,a.end_eq k (le_of_not_gt h)]

theorem adjust_bound (t : Taper W S η χ) (he : 0 ≤ η) (k : ℕ) (p : Raw) :
    |adjust σ H A χ k p| ≤ H*η := by
  have c (i) (j : Fin 3) : |incomingChange σ A χ i p j| ≤ η * (1/2) := by
    rw [incomingChange,abs_mul]
    have h := (a.ok i p true).1 j.castSucc
    exact mul_le_mul (t.near _ _ (adj_prev _ _ _)) (abs_le.mpr
      ⟨by linarith,by linarith⟩) (abs_nonneg _) he
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => η) fun i _ =>
    (abs_add_le _ _).trans (by linarith only [c i 1,c i 2])).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) he

theorem cut_sum (χ : Raw → ℝ) (k p b) : (∑ j, cut σ H A χ k p b j) = 2 := by
  have e := (a.ok k p b).2
  rw [Fin.sum_univ_four] at e ⊢
  cases b
  · simp [cut,shrink]
    linear_combination χ p * e
  simp [cut,shrink]
  rw [a.adjust_step χ k p]
  simp [incomingChange]
  linear_combination χ p * e

theorem cut_hor (χ : Raw → ℝ) (k p) (j : Fin 3) :
    cut σ H A χ k p false j.castSucc =
      cut σ H A χ k (p+hop (σ k) j) true j.castSucc := by
  have h := a.hor k p j
  fin_cases j <;> simp [cut,hop] at h ⊢ <;> rw [h]

theorem cut_ver (χ : Raw → ℝ) (k p) :
    cut σ H A χ k p false 3 = cut σ H A χ (k+1) p true 3 := by
  simp [cut,a.ver]

theorem cut_above (χ : Raw → ℝ) {k : ℕ} (hk : H ≤ k) (p b j) :
    cut σ H A χ k p b j = 1/2 := by
  cases b <;> fin_cases j <;>
    simp [cut,adjust,Ico_eq_empty_of_le hk,Ico_eq_empty_of_le (by omega : H ≤ k+1),
      shrink,a.end_eq k hk]

end Trial
end
end IceEntropy.Prism
