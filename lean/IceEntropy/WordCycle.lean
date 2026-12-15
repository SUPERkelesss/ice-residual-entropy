module

public import IceEntropy.PhysicalBoxes
public import IceEntropy.CycleTrace
public import IceEntropy.WordCore

/-! Exact cycle formula for a repeated nonempty stacking word. -/

@[expose] public section
namespace IceEntropy.WordCycle
open IceWord PhysicalBoxes Matrix Finset
noncomputable section

def pattern (u : List Bool) : Pattern (Fin u.length) where
  step := finRotate _
  carry i := decide (i.val + 1 = u.length)
  sign := u.get

variable {n : Type*}

def split (I n : Type*) (l : ℕ) :
    (I × Fin (l+1) → n) ≃ (I → n) × (I → Fin l → n) where
  toFun x := (fun i => x (i,0), fun i j => x (i,j.succ))
  invFun p z := (Fin.cons (p.1 z.1) (p.2 z.1) : Fin (l+1) → n) z.2
  left_inv x := by funext ⟨i,j⟩; cases j using Fin.cases <;> simp
  right_inv p := by simp

variable (M : Matrix n n ℝ)

def entry (b : Bool) := if b then M else M.transpose

def path (b : Bool) (v : List Bool) (i j : n) (u : Fin v.length → n) :=
  let x : Fin (v.length+1) → n := Fin.cons i u
  let A := fun k : Fin (v.length+1) => entry M ((b::v).get k)
  (∏ k : Fin v.length, A k.castSucc (x k.castSucc) (u k)) *
    A (Fin.last _) (x (Fin.last _)) j

theorem path_cons (b c : Bool) (v : List Bool) (i j k : n) (u : Fin v.length → n) :
    path M b (c::v) i j (Fin.cons k u) = entry M b i k * path M c v k j u := by
  unfold path
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ, mul_assoc]
  simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ,
    ← Fin.succ_last, List.get_cons_zero]
  rfl

variable [Fintype n] [DecidableEq n]

theorem word_apply (b : Bool) (v : List Bool) (i j : n) :
    wordMat M (b::v) i j = ∑ u, path M b v i j u := by
  induction v generalizing b i with
  | nil => simp [path, entry, wordMat_cons, wordMat_nil, Fin.last_zero]
  | cons c v ih =>
    rw [wordMat_cons, Matrix.mul_apply]
    let e := Fin.consEquiv (n := v.length) (fun _ => n)
    erw [← Equiv.sum_comp e (path M b (c::v) i j), Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [ih, mul_sum]
    exact sum_congr rfl fun u _ => (path_cons M b c v i j k u).symm

theorem trace_word (b : Bool) (v : List Bool) (r : ℕ) :
    Matrix.trace (wordMat M (b::v) ^ (r+1)) =
      ∑ x : Fin (r+1) × Fin (b::v).length → n, ∏ z,
        (if (b::v).get z.2 then M else M.transpose)
          (x z) (x (PhysicalBoxes.next (pattern (b::v)) (r+1) z)) := by
  let e := split (Fin (r+1)) n v.length
  erw [CycleTrace.trace_pow, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [word_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  have hr (j : Fin v.length) : PhysicalBoxes.next (pattern (b::v)) (r+1) (i,j.castSucc) =
      (i,j.succ) := by
    have hn : j.val + 1 ≠ v.length + 1 := by omega
    simp only [PhysicalBoxes.next, pattern, Equiv.coe_fn_mk, List.length_cons,
      Fin.val_castSucc, decide_eq_true_eq, hn, ite_false]
    exact congrArg (Prod.mk i) (show finRotate _ j.castSucc = j.succ from finRotate_of_lt j.isLt)
  have hl : PhysicalBoxes.next (pattern (b::v)) (r+1) (i,Fin.last v.length) =
      (finRotate _ i,0) := by
    simp only [PhysicalBoxes.next, pattern, Equiv.coe_fn_mk, List.length_cons,
      Fin.val_last, decide_eq_true_eq, ite_true, finRotate_last]
  erw [Fin.prod_univ_castSucc (n := v.length)]
  simp only [hr, hl, e, split, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ, path, entry]

end
end IceEntropy.WordCycle
