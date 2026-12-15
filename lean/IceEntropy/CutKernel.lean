module

public import IceEntropy.LayerToggles
public import IceEntropy.FourierVertex

/-! Fourier kernels on a transverse cut with a prescribed set of blank bits. -/

@[expose] public section
namespace IceEntropy.CutKernel
open Layers LayerToggles FourierVertex Finset
noncomputable section

variable {Q : Type*}

def B [Fintype Q] (s : Bool) (u x : Mask Q) : ℂ := ∏ p, phase s (x p) (u p)

def mask [DecidableEq Q] (S : Finset Q) : Mask Q := fun p => decide (p ∈ S)

def sign (S : Finset Q) (x : Mask Q) : ℝ := ∏ p ∈ S, if x p then -1 else 1

variable [DecidableEq Q] {S T : Finset Q}

def slot (S T : Finset Q) (s : Bool) (x y : Mask Q) (p : Q) (b : Bool) : ℂ :=
  if p ∈ T → b = false then
    phase s (x p) (if p ∈ S then !b else b) * phase (!s) (y p) b
  else 0

theorem slot_sum (hst : S ⊆ T) (s : Bool) (x y : Mask Q) (p : Q) :
    ∑ b, slot S T s x y p b =
      if p ∉ T → x p = y p then
        (if p ∉ T then (2:ℂ) else 1) * (if p ∈ S then phase s (x p) true else 1)
      else 0 := by
  by_cases ht : p ∈ T
  · by_cases hs : p ∈ S <;> simp [slot,ht,hs,phase]
  have hs : p ∉ S := fun h => ht (hst h)
  cases s
  · simpa only [slot,ht,hs,not_false_eq_true,false_implies,ite_true,ite_false,
      Bool.not_false,true_implies,one_mul,mul_comm,eq_comm] using wire (y p) (x p)
  · simpa [slot,ht,hs] using wire (x p) (y p)

variable [Fintype Q]

theorem pinned (hst : S ⊆ T) (s : Bool) (x y : Mask Q) :
    (∑ u : Mask Q, if ∀ p ∈ T, u p = false then
      B s (change (mask S) u) x * B (!s) u y else 0) =
    if ∀ p ∉ T, x p = y p then
      (2:ℂ)^(Fintype.card Q - T.card) * (if s then Complex.I else -Complex.I)^S.card *
        (sign S x : ℂ) else 0 := by
  have factor (u : Mask Q) :
      (if ∀ p ∈ T, u p = false then B s (change (mask S) u) x * B (!s) u y else 0) =
      ∏ p, slot S T s x y p (u p) := by
    unfold slot B
    rw [Fintype.prod_ite_zero,prod_mul_distrib]
    simp only [change,mask,decide_eq_true_eq]
  simp_rw [factor]
  rw [← Fintype.prod_sum (slot S T s x y)]
  simp_rw [slot_sum hst]
  rw [Fintype.prod_ite_zero,prod_mul_distrib]
  have hc : ∏ p : Q, (if p ∉ T then (2:ℂ) else 1) = (2:ℂ)^(Fintype.card Q - T.card) := by
    rw [← prod_filter (fun p => p ∉ T) (fun _ => (2:ℂ)), prod_const]
    have he : (univ.filter fun p => p ∉ T) = univ \ T := by ext; simp
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ]
  have hs : ∏ p : Q, (if p ∈ S then phase s (x p) true else 1) =
      (if s then Complex.I else -Complex.I)^S.card * (sign S x : ℂ) := by
    rw [← prod_filter (fun p => p ∈ S) (fun p => phase s (x p) true)]
    have he : (univ.filter fun p => p ∈ S) = S := by ext; simp
    rw [he]
    simp only [phase,ite_true,prod_mul_distrib,prod_const,sign,Complex.ofReal_prod,
      apply_ite Complex.ofReal,Complex.ofReal_neg,Complex.ofReal_one]
  rw [hc,hs,mul_assoc]

theorem unpinned (s : Bool) (x y : Mask Q) :
    ∑ u, B s u x * B (!s) u y = if x = y then (2:ℂ)^Fintype.card Q else 0 := by
  have hz (u : Mask Q) : change (mask ∅) u = u := by funext p; simp [change,mask]
  simpa [hz,sign,funext_iff] using pinned (S := ∅) (T := ∅) (Subset.refl _) s x y

end
end IceEntropy.CutKernel
