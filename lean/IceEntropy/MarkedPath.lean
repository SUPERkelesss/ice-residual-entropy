module

public import IceEntropy.TracePaths

/-! One marked step in a labelled path. Closing the path removes the dependence
on the position of the mark by cyclicity of the trace. -/

@[expose] public section

namespace IceEntropy.TracePaths

open Matrix Finset

variable {n α : Type*} [DecidableEq n] [Fintype n] [Fintype α]
  (K f : n → n → α → ℝ) {r : ℕ}

theorem marked_apply (i : Fin r) (x y : n) :
    ∑ u : Fin r → n × α, weightTo K (x,u) y *
      f (src (x,u) i) (dst (x,u) i) (label (x,u) i) =
    (transfer K ^ i.val * (transfer (fun a b c => K a b c * f a b c) *
      transfer K ^ (r - (i.val + 1)))) x y := by
  induction r generalizing x with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    let e := Fin.consEquiv (n := r) (fun _ => n × α)
    rw [← Equiv.sum_comp e (fun u => weightTo K (x,u) y *
      f (src (x,u) i) (dst (x,u) i) (label (x,u) i)),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, weightTo_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, pow_zero, Matrix.one_mul, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      rw [pow_apply, transfer, Matrix.of_apply, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      change K x k a * weightTo K (k,u) y * f x k a = _
      rw [mul_right_comm]
    | succ j =>
      rw [Fin.val_succ, pow_succ', Matrix.mul_assoc, Matrix.mul_apply,
        Nat.succ_sub_succ_eq_sub]
      apply sum_congr rfl
      intro k _
      rw [← ih j k, transfer, Matrix.of_apply, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      have hv (l : Fin (r + 1)) :
          vertex ((x, Fin.cons (k,a) u) : Path n α (r+1)) l.succ = vertex (k,u) l := by
        cases l using Fin.cases <;> simp [vertex]
      simp only [src, dst, label, ← Fin.succ_castSucc, hv, Fin.cons_succ, mul_assoc]

theorem marked_trace (i : Fin r) :
    ∑ p : Path n α r, weight K p * f (src p i) (dst p i) (label p i) =
      Matrix.trace (transfer (fun u v a => K u v a * f u v a) * transfer K ^ (r - 1)) := by
  let A := transfer (fun u v a => K u v a * f u v a)
  calc
    _ = Matrix.trace (transfer K ^ i.val * (A * transfer K ^ (r - (i.val + 1)))) := by
      rw [Fintype.sum_prod_type, Matrix.trace]
      exact sum_congr rfl fun x _ => marked_apply K f i x x
    _ = _ := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add,
        show r - (i.val + 1) + i.val = r - 1 by omega]

end IceEntropy.TracePaths
