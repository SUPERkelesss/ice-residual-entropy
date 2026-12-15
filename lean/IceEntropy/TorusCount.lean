module

public import IceEntropy.CycleTrace
public import IceEntropy.Layers
public import IceEntropy.NetworkCount

/-! Exact arrow counts from colour transfer traces on finite tori. -/

@[expose] public section
namespace IceEntropy.TorusCount
open Finset ColorVertex Layers ClosedIce TracePaths
noncomputable section

theorem count_pos {N : Type*} [Fintype N] [DecidableEq N] (e : Routing N) :
    0 < (network e).count := by
  have nn (x : N → Ports) : 0 ≤ weight w x :=
    prod_nonneg (fun i _ => Nat.cast_nonneg _)
  let z : N → Ports := fun _ _ => false
  have hz : send e z = z := by funext i k; rw [send_apply]
  have hp : 0 < weight w z := by
    apply prod_pos
    intro i _
    simp [w,wNat,z]
  have h : 0 < partition e w := by
    apply sum_pos' (fun x _ => mul_nonneg (nn x) (nn _))
    exact ⟨z,mem_univ _,by rw [hz]; exact mul_pos hp hp⟩
  rw [color_to_arrow,partition_ice_eq_count] at h
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at h
  exact lt_irrefl _ h

def pairNext (r : ℕ) : Equiv.Perm (Fin (r+1) × Bool) where
  toFun p := if p.2 then (finRotate (r+1) p.1,false) else (p.1,true)
  invFun p := if p.2 then (p.1,false) else ((finRotate (r+1)).symm p.1,true)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

variable {Q : Type*} (d : Offsets Q)

def cubic (r : ℕ) := route (finRotate (r+1)) (fun _ => d)
def hexagonal (r : ℕ) := route (pairNext r) (fun p => if p.2 then reverse d else d)

variable [Fintype Q] [DecidableEq Q]

def matrix := transfer (localWeight w d)

theorem cubic_trace (r : ℕ) :
    Matrix.trace (matrix d ^ (r+1)) =
      2 ^ (2 * Fintype.card Q * (r+1)) * ((network (cubic d r)).count : ℝ) := by
  have h : Matrix.trace (matrix d ^ (r+1)) = partition (cubic d r) w := by
    rw [CycleTrace.trace_pow,cubic,Layers.contraction]
    rfl
  rw [h,color_to_arrow,partition_ice_eq_count,Fintype.card_prod,Fintype.card_fin]
  ring

theorem hexagonal_trace (r : ℕ) :
    Matrix.trace ((matrix d * (matrix d).transpose) ^ (r+1)) =
      2 ^ (4 * Fintype.card Q * (r+1)) * ((network (hexagonal d r)).count : ℝ) := by
  have h : Matrix.trace ((matrix d * (matrix d).transpose) ^ (r+1)) =
      partition (hexagonal d r) w := by
    rw [CycleTrace.trace_mul_pow,hexagonal,Layers.contraction]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [show (univ : Finset Bool) = {false,true} by decide, prod_insert (by decide), prod_singleton]
    simp only [pairNext, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false, ite_true, reversed, matrix]
  rw [h,color_to_arrow,partition_ice_eq_count,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  ring

theorem cubic_pos (r : ℕ) : 0 < (network (cubic d r)).count := count_pos _
theorem hexagonal_pos (r : ℕ) : 0 < (network (hexagonal d r)).count := count_pos _

end
end IceEntropy.TorusCount
