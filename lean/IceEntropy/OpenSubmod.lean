module

public import IceEntropy.ReplicaSubmod
public import IceEntropy.PrismCompare

/-! The same finite prism works for the four potentials in the
submodular inequality. Only incoming stubs occur on this face. -/

@[expose] public section
namespace IceEntropy.OpenRouting
open Finset Replica ColorVertex Real ClosedIce
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N] {r : Routing N}
  {w : Finset (Slot N)} {t : Finset (Port N)}

theorem submod (a : Exposed r w t) (side : ∀ k ∈ t, k.1.2 = true) (f g : Port N → ℝ) :
    action r w t (f ⊓ g) + action r w t (f ⊔ g) ≤ action r w t f + action r w t g := by
  let b := fun x : Filling r w => incoming x.val
  have h (v : Port N → ℝ) : log (raw r w t v) = priceAt b t v := by
    unfold priceAt massAt raw count
    congr 1
    refine sum_congr rfl fun z _ => congrArg exp (sum_congr rfl fun k hk => ?_)
    simp only [b,incoming,side k hk,ite_true]
  have e : (∑ k ∈ t, (f ⊓ g) k * (1/2)) + (∑ k ∈ t, (f ⊔ g) k * (1/2)) =
      (∑ k ∈ t, f k * (1/2)) + (∑ k ∈ t, g k * (1/2)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [← add_mul,← add_mul,Pi.inf_apply,Pi.sup_apply,min_add_max]
  simp only [action,h]
  linarith only [e,(positive r w a).submod f g]

end
end IceEntropy.OpenRouting

namespace IceEntropy.Prism
open Finset Layers OpenRouting OpenSheets FiniteRigidity
noncomputable section
variable {n u H W : ℕ} {σ : ℕ → Bool}

theorem face_submod (l : Fin (u+1) → Offsets (Side n)) (W : ℕ) (f g : Raw → ℝ) :
    face l W (expand n (f ⊓ g)) + face l W (expand n (f ⊔ g)) ≤
      face l W (expand n f) + face l W (expand n g) := by
  apply OpenRouting.submod (exposed l _) _ (lift u (expand n f)) (lift u (expand n g))
  intro k hk
  obtain ⟨p,_,rfl⟩ := mem_image.mp hk
  rfl

theorem has_frame (σ : ℕ → Bool) (hh : 0 < H) (W : ℕ) :
    ∃ (u : ℕ) (l : Fin (u+1) → Offsets (Side W)), Frame σ H W l := by
  cases H with
  | zero => omega
  | succ h =>
    let v := List.ofFn (fun i : Fin h => σ (i.val+1)) ++ [true]
    refine ⟨_,_,frame_order (Nat.le_succ W) (v := v) (s := σ 0) ?_ ?_⟩
    · simp [v]
    exact ⟨[true],by simp [startWord,List.ofFn_succ,v]⟩

end
end IceEntropy.Prism
