module

public import IceEntropy.FourierSheet
public import IceEntropy.TorusCount
public import IceEntropy.WordCore
public import IceEntropy.WordTranslation

/-! Change of basis and global arrow reversal for repeated nonempty words. -/

@[expose] public section
namespace IceEntropy.WordBasis

open Layers FourierVertex ColorVertex TracePaths TorusCount FourierSheet IceWord Finset
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (d : Offsets Q)

def arrow := transfer (localWeight ice d)

def y (v : List Bool) (r : ℕ) := wordMat (arrow d) (true :: v) ^ (r+1)

theorem word_relation (b : Bool) (v : List Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ Rel (wordMat (matrix d) (b::v)) (wordMat (arrow d) (b::v)) c := by
  have h (s : Bool) : Rel (if s then matrix d else (matrix d).transpose)
      (if s then arrow d else (arrow d).transpose) (2 ^ Fintype.card Q) := by
    cases s
    · simpa only [reversed, Bool.false_eq_true, ite_false, matrix, arrow] using sheet (reverse d)
    · exact sheet d
  induction v generalizing b with
  | nil =>
    rw [wordMat_cons, wordMat_cons, wordMat_nil, wordMat_nil, Matrix.mul_one, Matrix.mul_one]
    exact ⟨_, pow_ne_zero _ two_ne_zero, h b⟩
  | cons a v ih =>
    obtain ⟨c,hc,hr⟩ := ih a
    rw [wordMat_cons, wordMat_cons]
    exact ⟨_, mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero hc
      (pow_ne_zero _ two_ne_zero)), (h b).mul hr⟩

theorem relation (v : List Bool) (r : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ Rel (wordMat (matrix d) (true::v) ^ (r+1)) (y d v r) c := by
  obtain ⟨c,hc,h⟩ := word_relation d true v
  exact h.positive_power hc r

theorem arrow_nonnegative : ∀ x z, 0 ≤ arrow d x z := by
  intro x z
  have h (u : Q → Ports) : 0 ≤ ClosedIce.weight ice u := by
    apply prod_nonneg
    intro i _
    unfold ice
    split <;> simp
  exact sum_nonneg fun a _ => mul_nonneg (h _) (h _)

theorem y_nonnegative (v : List Bool) (r : ℕ) : ∀ x z, 0 ≤ y d v r x z := by
  have hw := wordMat_nonneg _ (arrow_nonnegative d) (true::v)
  have hn (k : ℕ) : ∀ x z, 0 ≤ (wordMat (arrow d) (true::v) ^ k) x z := by
    induction k with
    | zero =>
      intro x z
      rw [pow_zero, Matrix.one_apply]
      split <;> simp
    | succ k ih =>
      intro x z
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun i _ => mul_nonneg (ih x i) (hw i z)
  exact hn _

private def revMask : Equiv.Perm (Mask Q) :=
  ⟨fun x p => !(x p), fun x p => !(x p), by intro x; funext p; simp,
    by intro x; funext p; simp⟩

theorem arrow_flip (x z : Mask Q) :
    arrow d (fun p => !(x p)) (fun p => !(z p)) = arrow d x z := by
  let e : Equiv.Perm (Labels Q) :=
    ⟨fun a p i => !(a p i), fun a p i => !(a p i), by intro a; funext p i; simp,
      by intro a; funext p i; simp⟩
  have hc : ∀ t : Ports, (univ.filter fun i => !(t i)).card = 2 ↔
      (univ.filter fun i => t i).card = 2 := by decide +kernel
  have hb (u : Mask Q) (a : Labels Q) :
      ClosedIce.weight ice (bundle (revMask u) (e a)) = ClosedIce.weight ice (bundle u a) := by
    apply prod_congr rfl
    intro p _
    have he : bundle (revMask u) (e a) p = fun i => !(bundle u a p i) := by
      funext i
      cases i using Fin.cases <;> simp [revMask,e]
    rw [he]
    simp only [ice, hc]
  change (∑ a, localWeight ice d (revMask x) (revMask z) a) = ∑ a, localWeight ice d x z a
  rw [← Equiv.sum_comp e (localWeight ice d (revMask x) (revMask z))]
  apply sum_congr rfl
  intro a _
  have he : cross d (e a) = e (cross d a) := rfl
  rw [localWeight, he, hb, hb, localWeight]

theorem flip (v : List Bool) (r : ℕ) (x z : Mask Q) :
    y d v r (fun p => !(x p)) (fun p => !(z p)) = y d v r x z := by
  have h : WordTranslation.Invariant revMask (arrow d) := arrow_flip d
  exact (h.word (true::v)).pow (r+1) x z

end
end IceEntropy.WordBasis
