module

public import IceEntropy.LayerToggles

/-! Attach an arbitrary unmarked tail to a marked sheet. The
intermediate mask is part of the label and is fixed by each switch. -/

@[expose] public section
namespace IceEntropy.TailSheet
open Layers LayerToggles ColorVertex TracePaths Finset
noncomputable section

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q]
  (d : Offsets Q) (Y : Matrix (Mask Q) (Mask Q) ℝ)

def K (u v : Mask Q) (a : Labels Q × Mask Q) : ℝ :=
  localWeight w d u a.2 a.1 * Y a.2 v

theorem transfer_eq : transfer (K d Y) = transfer (localWeight w d) * Y := by
  ext u v
  rw [Matrix.mul_apply,transfer,Matrix.of_apply,Fintype.sum_prod_type,sum_comm]
  simp only [K,transfer,Matrix.of_apply,sum_mul]

omit [DecidableEq Q] in
theorem nonnegative (hy : ∀ u v, 0 ≤ Y u v) (u v : Mask Q) (a : Labels Q × Mask Q) :
    0 ≤ K d Y u v a :=
  mul_nonneg (LayerToggles.nonnegative d u a.2 a.1) (hy a.2 v)

def localData (A : ι → Window d) (h : Pairwise fun i j => Disjoint (A i).T (A j).T)
    (back : Bool) : TileAction.Local (K d Y) (fun i => (A i).toggle back)
      (fun i u _ a => (A i).score back u a.2 a.1) where
  perm i _ _ := Equiv.prodCongr (inner (A i).b) (Equiv.refl _)
  term i u v a := by
    change ((A i).toggle back).sign u *
      (localWeight w d (change (A i).m u) a.2 (inner (A i).b a.1) * Y a.2 v) =
      (localWeight w d u a.2 a.1 * Y a.2 v) * (A i).score back u a.2 a.1
    rw [← mul_assoc,(A i).term,mul_right_comm]
  disjoint i j hij u _ a := (A i).other (A j) (h hij) back u a.2 a.1

end
end IceEntropy.TailSheet
