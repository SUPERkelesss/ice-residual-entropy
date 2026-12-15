module

public import IceEntropy.SeamPressure
import all IceEntropy.SeamPressure

/-!
From disjoint colour toggles to a true change of weights.
A switch may leave most row masks inactive. Its commutation requirements
only concern the other *scalar* observables, not the transfer matrix.
-/

@[expose] public section
namespace IceEntropy.TileAction
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n ι α : Type*}

/-- A signed partial permutation, including a blockwise matrix unit
minus its transpose, in the original labelling of the transverse masks. -/
structure Toggle (n : Type*) where
  flip : n → n
  sign : n → ℝ
  inv : Function.Involutive flip
  neg : ∀ i, sign (flip i) = -sign i
  values : ∀ i, sign i = -1 ∨ sign i = 0 ∨ sign i = 1

variable [DecidableEq n]
namespace Toggle

def op (s : Toggle n) : Matrix n n ℝ :=
  Matrix.of fun i j => if s.flip i = j then s.sign i else 0

theorem skew (s : Toggle n) : (s.op)ᴴ = -s.op := by
  ext i j
  have eq : s.flip j = i ↔ s.flip i = j :=
    ⟨fun h => by rw [← h, s.inv j], fun h => by rw [← h, s.inv i]⟩
  by_cases e : s.flip i = j
  · subst j
    simp [op,s.inv i,s.neg]
  · simp [op,e,eq]

variable [Fintype n]

theorem row (s : Toggle n) (X : Matrix n n ℝ) (i j : n) :
    (s.op * X) i j = s.sign i * X (s.flip i) j := by
  simp [Matrix.mul_apply,op,ite_mul]

theorem cube (s : Toggle n) : s.op * (s.op * s.op) = -s.op := by
  ext i j
  rw [s.row, s.row, s.inv i, s.neg]
  by_cases h' : s.flip i = j
  · rcases s.values i with h|h|h <;> simp [h,op,h']
  · simp [op,h']

theorem contraction (s : Toggle n) : ‖s.op‖ ≤ 1 := by
  let X := s.op
  have h : star X = -X := s.skew
  have h3 : X * (X * X) = -X := s.cube
  have norm : ‖X * X‖ = ‖X‖ * ‖X‖ := by
    simpa only [h, neg_mul, norm_neg] using CStarRing.norm_star_mul_self (x := X)
  have h4 : star (X*X) * (X*X) = -(X*X) := by
    rw [star_mul,h,neg_mul_neg,mul_assoc,h3,mul_neg]
  have h2 : ‖X * X‖ = ‖X * X‖ * ‖X * X‖ := by
    simpa only [h4,norm_neg] using CStarRing.norm_star_mul_self (x := X*X)
  have h1 : ‖X * X‖ ≤ 1 := by nlinarith
  change ‖X‖ ≤ 1
  nlinarith

end Toggle

/-- Changing a row mask is absorbed by a permutation of the sheet
fillings. A switch at i preserves every factor attached to another box.
Zero weight entries are allowed. -/
structure Local (K : n → n → α → ℝ) (s : ι → Toggle n)
    (f : ι → n → n → α → ℝ) where
  perm : ι → n → n → (α ≃ α)
  term : ∀ i u v a, (s i).sign u * K ((s i).flip u) v (perm i u v a) =
    K u v a * f i u v a
  disjoint : ∀ i j, i ≠ j → ∀ u v a,
    f j ((s i).flip u) v (perm i u v a) = f j u v a

variable [Fintype α] [Fintype n] [DecidableEq ι]
    {K : n → n → α → ℝ} {s : ι → Toggle n} {f : ι → n → n → α → ℝ}

def base (K : n → n → α → ℝ) : Matrix n n ℝ := Matrix.of fun u v => ∑ a, K u v a

def tilted (K : n → n → α → ℝ) (f : ι → n → n → α → ℝ)
    (I : Finset ι) (t : ℝ) (u v : n) (a : α) : ℝ :=
  K u v a * ∏ j ∈ I, (1+t*f j u v a)

theorem one_change (h : Local K s f) (i : ι) (I : Finset ι) (hi : i ∉ I) (t : ℝ) :
    (1+t • (s i).op) * base (tilted K f I t) = base (tilted K f (insert i I) t) := by
  ext u v
  rw [add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Toggle.row]
  unfold base
  simp only [Matrix.of_apply]
  rw [← Equiv.sum_comp (h.perm i u v) (tilted K f I t ((s i).flip u) v),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have other :
      (∏ j ∈ I, (1+t*f j ((s i).flip u) v (h.perm i u v a))) =
      ∏ j ∈ I, (1+t*f j u v a) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [h.disjoint i j (fun e => hi (e ▸ hj))]
  unfold tilted
  rw [Finset.prod_insert hi, other, ← mul_assoc ((s i).sign u), h.term]
  ring

/-- Exact identity for the full sheet. There is no Taylor truncation. -/
theorem sheet (h : Local K s f) (w : List ι) (hw : w.Nodup) (t : ℝ) :
    SeamPressure.insertions (fun i => (s i).op) w t * base K =
      base (tilted K f w.toFinset t) := by
  induction w with
  | nil =>
    simp [SeamPressure.insertions,tilted,base]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp hw
    rw [show SeamPressure.insertions (fun j => (s j).op) (i::w) t =
       (1 + t • (s i).op) * SeamPressure.insertions (fun j => (s j).op) w t from rfl,
      mul_assoc,ih hw,List.toFinset_cons]
    exact one_change h i w.toFinset (by simpa) t

end
end IceEntropy.TileAction
