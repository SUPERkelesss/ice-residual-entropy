module

public import IceEntropy.TrailMinimum
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace IceEntropy.TrailMinimum

variable {E : Type*}

def Tagged (h : E → ℤ) (T : ℤ → E → E) (R : ℕ) (x : E) : Prop :=
  Marked (fun i => h (T i x)) R 0

variable (h : E → ℤ) (T : ℤ → E → E) (R : ℕ)
  (t0 : ∀ x, T 0 x = x) (add : ∀ i j x, T (i+j) x = T i (T j x))
include t0 add

theorem packing_injective :
    Function.Injective (fun p : {x // Tagged h T R x} × Fin (R+1) =>
      T (p.2.val : ℤ) p.1.val) := by
  rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ (e : T (i.val : ℤ) x = T (j.val : ℤ) y)
  let d := (i.val : ℤ) - j.val
  have hd : T d x = y := by
    rw [show d = -(j.val : ℤ) + i.val by unfold d; omega, add, e, ← add, neg_add_cancel, t0]
  have mark : Marked (fun k => h (T k x)) R d := by
    intro k hk hk'
    have hm := hy (k-d) (by omega) (by omega)
    simp only [t0, ← hd, ← add, sub_add_cancel] at hm
    exact hm.imp id (fun a => ⟨a.1,by omega⟩)
  have dz : 0 = d := by
    by_contra hn
    have hs := separated hx mark hn
    rw [← Int.natCast_natAbs] at hs
    unfold d at hs
    omega
  rw [← dz,t0] at hd
  have ij : i = j := by unfold d at dz; omega
  subst y
  subst j
  rfl

theorem packing_card [Fintype E] :
    Nat.card {x // Tagged h T R x} * (R+1) ≤ Fintype.card E := by
  simpa only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := E)] using
    Nat.card_le_card_of_injective _ (packing_injective h T R t0 add)

end IceEntropy.TrailMinimum
