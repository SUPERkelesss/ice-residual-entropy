module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-! Packing disjoint right translates of a nonempty finite support. -/

@[expose] public section
namespace IceEntropy.TranslatePacking
open Finset

variable {Q : Type*} [AddGroup Q] [DecidableEq Q]

def shift (T : Finset Q) (z : Q) : Finset Q := T.image (fun p => p + z)

variable [Fintype Q]

/-- Maximality forces every candidate translate to meet a chosen one. -/
theorem maximal_packing (T : Finset Q) (hT : T.Nonempty) :
    ∃ S : Finset Q,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (shift T x) (shift T y)) ∧
      ∀ u : Q, ∃ z ∈ S, ∃ p ∈ T, ∃ q ∈ T, p + u = q + z := by
  classical
  let good (S : Finset Q) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (shift T x) (shift T y)
  let choices := univ.filter good
  obtain ⟨S, hs, hmax⟩ := exists_max_image choices card
    (show choices.Nonempty from ⟨∅, by simp [choices, good]⟩)
  have hg := (mem_filter.mp hs).2
  refine ⟨S, hg, fun u => ?_⟩
  by_contra h
  have hu : u ∉ S := by
    obtain ⟨p,hp⟩ := hT
    exact fun hm => h ⟨u,hm,p,hp,p,hp,rfl⟩
  have hd (z : Q) (hz : z ∈ S) : Disjoint (shift T u) (shift T z) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨p,hp,he⟩ := mem_image.mp hw
    obtain ⟨q,hq,he'⟩ := mem_image.mp hw'
    exact h ⟨z,hz,p,hp,q,hq,he.trans he'.symm⟩
  have hi : good (insert u S) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxs <;> rcases mem_insert.mp hy with rfl | hys
    · exact (hxy rfl).elim
    · exact hd _ hys
    · exact (hd _ hxs).symm
    · exact hg _ hxs _ hys hxy
  have hl := hmax (insert u S) (mem_filter.mpr ⟨mem_univ _, hi⟩)
  rw [card_insert_of_notMem hu] at hl
  exact Nat.not_succ_le_self _ hl

/-- The covering map uses ordered differences, so commutativity is unnecessary. -/
theorem packing (T : Finset Q) (hT : T.Nonempty) :
    ∃ (m : ℕ) (z : Fin m → Q),
      Pairwise (fun i j => Disjoint (shift T (z i)) (shift T (z j))) ∧
      Fintype.card Q ≤ m * T.card * T.card := by
  obtain ⟨S, hg, hc⟩ := maximal_packing T hT
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨Fintype.card ↥S, fun i => (e i).val, ?_, ?_⟩
  · intro i j hij
    exact hg _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  · let f : (↥S × ↥T) × ↥T → Q := fun t => -t.1.2.val + (t.2.val + t.1.1.val)
    have hf : Function.Surjective f := by
      intro u
      obtain ⟨z,hz,p,hp,q,hq,he⟩ := hc u
      refine ⟨((⟨z,hz⟩,⟨p,hp⟩),⟨q,hq⟩), ?_⟩
      change -p + (q + z) = u
      rw [← he, neg_add_cancel_left]
    simpa [Fintype.card_prod] using Fintype.card_le_of_surjective f hf

end IceEntropy.TranslatePacking
