module

public import IceEntropy.ClosedIce
public import IceEntropy.Basic

/-! Bridge between the port partition function and the network orientation count. -/

@[expose] public section
namespace IceEntropy.ClosedIce
open Finset ColorVertex FourierVertex
noncomputable section

variable {N : Type*} (e : Routing N)

/-- The first end is at U, indexed by true. Bonds are indexed at V. -/
def network : Network (Bool × N) (N × Fin 4) where
  ends b := ((true, (e b).1), (false, b.1))
  no_loop b := by simp

variable [Fintype N] [DecidableEq N]

theorem inDeg_U (o : N × Fin 4 → Bool) (u : N) :
    (network e).inDeg o (true,u) =
      (univ.filter fun i => o (e.symm (u,i))).card := by
  unfold Network.inDeg
  rw [card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, card_filter]
  have h (v : N) (i : Fin 4) :
      (if (network e).head o (e.symm (v,i)) = (true,u) then 1 else 0 : ℕ) =
      if v = u then (if o (e.symm (v,i)) then 1 else 0) else 0 := by
    cases hh : o (e.symm (v,i)) <;> simp [Network.head, network, hh]
  simp_rw [h]
  simp

theorem inDeg_V (o : N × Fin 4 → Bool) (v : N) :
    (network e).inDeg o (false,v) =
      (univ.filter fun i => o (v,i) = false).card := by
  unfold Network.inDeg
  rw [card_filter, Fintype.sum_prod_type, card_filter]
  have h (u : N) (i : Fin 4) :
      (if (network e).head o (u,i) = (false,v) then 1 else 0 : ℕ) =
      if u = v then (if o (u,i) = false then 1 else 0) else 0 := by
    cases hh : o (u,i) <;> simp [Network.head, network, hh]
  simp_rw [h]
  simp

theorem iceRule_iff (o : N × Fin 4 → Bool) :
    (network e).IceRule o ↔
      (∀ v, (univ.filter fun i => o (v,i)).card = 2) ∧
      (∀ u, (univ.filter fun i => o (e.symm (u,i))).card = 2) := by
  have hc : ∀ x : Ports, (univ.filter fun i => x i = false).card = 2 ↔
      (univ.filter fun i => x i).card = 2 := by decide +kernel
  simp only [Network.IceRule, Prod.forall, Bool.forall_bool, inDeg_V, inDeg_U]
  exact and_congr (forall_congr' fun v => hc (fun i => o (v,i))) Iff.rfl

theorem partition_ice_eq_count :
    partition e ice = ((network e).count : ℝ) := by
  classical
  unfold partition Network.count
  rw [← sum_boole, ← Equiv.sum_comp (Equiv.curry N (Fin 4) Bool)]
  refine sum_congr rfl fun o _ => ?_
  rw [iceRule_iff]
  have hw (x : N → Ports) : weight ice x =
      if ∀ v, (univ.filter fun i => x v i).card = 2 then 1 else 0 := by
    simp only [weight, ice, Fintype.prod_ite_zero, prod_const_one]
  rw [hw, hw]
  simp only [Equiv.curry_apply, send_apply]
  split_ifs <;> simp_all
  · rename_i hv _ hn
    obtain ⟨v, hv'⟩ := hn
    exact hv' (hv v)
  · rename_i hn h
    obtain ⟨v, hv'⟩ := hn
    exact hv' (h.1 v)

end
end IceEntropy.ClosedIce
