module

public import IceEntropy.WordFree
public import IceEntropy.PositivePerron
public import IceEntropy.ColourCone
public import IceEntropy.TorusCount

/-! Comparing the pure cubic trace to any word. The two factors of
the mask dimension come from the Perron estimate and closing the seam. -/

@[expose] public section
namespace IceEntropy.ColourCone
open Layers PositiveExpansion Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q] {X : Matrix (Mask Q) (Mask Q) ℝ}

omit [Fintype Q] [DecidableEq Q] in
theorem Good.transpose (hx : Good X) : Good X.transpose := by
  unfold Good at *
  exact hx.comp (u := Prod.swap) (fun _ _ => rfl)

theorem Good.wordMat (hx : Good X) (w : List Bool) : Good (IceWord.wordMat X w) := by
  induction w with
  | nil => rw [IceWord.wordMat_nil]; exact identity
  | cons b w ih =>
    rw [IceWord.wordMat_cons]
    cases b
    · exact hx.transpose.mul ih
    · exact hx.mul ih

theorem Good.close (hx : Good X) :
    (∑ i, ∑ j, X i j) ≤ 2 ^ Fintype.card Q * X.trace := by
  classical
  let a (p : Q) (z : Mask Q × Mask Q) := Bool.xor (z.1 p) (z.2 p)
  have lin (p : Q) : Lin (a p) := by
    have shuffle : ∀ u v w x : Bool, Bool.xor (Bool.xor u v) (Bool.xor w x) =
        Bool.xor (Bool.xor u w) (Bool.xor v x) := by decide
    intro x y
    exact shuffle (x.1 p) (y.1 p) (x.2 p) (y.2 p)
  have eq (x y : Mask Q) : (∀ p ∈ univ, a p (x,y) = false) ↔ x = y := by
    have e : ∀ b c : Bool, Bool.xor b c = false ↔ b = c := by decide
    simp only [a,mem_univ,forall_const,e,funext_iff]
  unfold Good at hx
  have h := Cone.pins univ a lin hx
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.card_univ] at h
  simp only [eq] at h
  simpa [Matrix.trace] using h

end IceEntropy.ColourCone

namespace IceEntropy.WordComparison
open Layers TracePaths TorusCount ColourCone
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem good (d : Offsets Q) (w : List Bool) (r : ℕ) :
    Good (IceWord.wordMat (matrix d) w ^ r) :=
  ((sheet d).wordMat w).pow r

theorem compare (d : Offsets Q) (w : List Bool) (r : ℕ) :
    (matrix d ^ (w.length * r)).trace ≤
      (2 : ℝ) ^ (2 * Fintype.card Q) * (IceWord.wordMat (matrix d) w ^ r).trace := by
  have hn (u v : Mask Q) : 0 ≤ matrix d u v := by
    simp only [matrix, transfer, Matrix.of_apply]
    exact Finset.sum_nonneg fun a _ => LayerToggles.nonnegative d u v a
  have h := IceWord.trace_le_total (matrix d) hn PositivePerron.exists_data w r
  apply h.trans
  have card : (Fintype.card (Mask Q) : ℝ) = 2 ^ Fintype.card Q := by simp [Mask]
  rw [card,two_mul,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (good d w r).close (by positivity)

end IceEntropy.WordComparison
