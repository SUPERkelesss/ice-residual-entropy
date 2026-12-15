module

public import IceEntropy.WindowTranslation
public import IceEntropy.TorusCount
public import IceEntropy.WordCore

/-! Translation of local insertions through arbitrary stacking words. -/

@[expose] public section
namespace IceEntropy.WordTranslation
open Matrix IceWord TorusGeometry LayerToggles WindowTranslation TileAction ColorVertex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_wordMat_le (M : Matrix n n ℝ) (v : List Bool) :
    ‖wordMat M v‖ ≤ ‖M‖ ^ v.length := by
  induction v with
  | nil =>
    rw [wordMat_nil, List.length_nil, pow_zero]
    have h : ‖(1 : Matrix n n ℝ)‖ = ‖(1 : Matrix n n ℝ)‖ * ‖(1 : Matrix n n ℝ)‖ := by
      simpa using CStarRing.norm_star_mul_self (x := (1 : Matrix n n ℝ))
    nlinarith
  | cons b v ih =>
    rw [wordMat_cons, List.length_cons, pow_succ']
    have ht : ‖Mᵀ‖ = ‖M‖ := by simpa using Matrix.l2_opNorm_conjTranspose M
    refine (norm_mul_le _ _).trans ?_
    cases b <;> simpa only [Bool.false_eq_true, ite_false, ite_true, ht] using
      (mul_le_mul_of_nonneg_left ih (norm_nonneg M))

def Invariant (e : Equiv.Perm n) (M : Matrix n n ℝ) : Prop :=
  ∀ i j, M (e i) (e j) = M i j

variable {e : Equiv.Perm n} {M L : Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] in
theorem Invariant.transpose (h : Invariant e M) : Invariant e Mᵀ :=
  fun i j => h j i

omit [DecidableEq n] in
theorem Invariant.mul (h : Invariant e M) (g : Invariant e L) : Invariant e (M * L) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e (fun k => M (e i) k * L k (e j))]
  exact Finset.sum_congr rfl fun k _ => by rw [h i k, g k j]

omit [Fintype n] in
theorem invariant_one (e : Equiv.Perm n) : Invariant e (1 : Matrix n n ℝ) := by
  intro i j
  simp [Matrix.one_apply]

theorem Invariant.word (h : Invariant e M) (v : List Bool) : Invariant e (wordMat M v) := by
  induction v with
  | nil => exact invariant_one e
  | cons b v ih =>
    rw [wordMat_cons]
    cases b
    · exact h.transpose.mul ih
    · exact h.mul ih

theorem Invariant.pow (h : Invariant e M) (r : ℕ) : Invariant e (M ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact invariant_one e
  | succ r ih => rw [pow_succ]; exact ih.mul h

variable {a b : ℕ} [NeZero a] [NeZero b]

theorem trace_shiftWindow (A : Window (positive a b)) (z : Q a b) (back : Bool)
    (v : List Bool) (r : ℕ) :
    (((shiftWindow A z).toggle back).op * wordMat (TorusCount.matrix (positive a b)) v ^ r).trace =
      ((A.toggle back).op * wordMat (TorusCount.matrix (positive a b)) v ^ r).trace := by
  let X := wordMat (TorusCount.matrix (positive a b)) v ^ r
  have h : Invariant (shiftMask z) (TorusCount.matrix (positive a b)) := by
    intro i j
    simpa only [pow_one, TorusCount.matrix] using translation_pow z w 1 i j
  have hx : Invariant (shiftMask z) X := (h.word v).pow r
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp (shiftMask z)
    (Matrix.diag (((shiftWindow A z).toggle back).op * X))]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Matrix.diag_apply, Toggle.row]
  have hf : change (shiftWindow A z).m (shiftMask z u) = shiftMask z (change A.m u) := rfl
  simp only [Window.toggle, hf, shift_bit]
  exact congrArg (_ * ·) (hx (change A.m u) u)

end IceEntropy.WordTranslation
