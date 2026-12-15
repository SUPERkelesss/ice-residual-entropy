module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Algebra used in the proof of the lower bound for Eulerian orientations.
The graphical interpretations, the non-backtracking estimates and the
passage to the limit are given in paper/eulerian-smoothing.md. -/

public section
namespace IceEntropy.EulerianSmoothing

/-- Write the even degree as 2(k+2). -/
def W (k : ℕ) (x y : ℝ) := (x^2 + y^2)^(k+2)

def T (k : ℕ) (x y : ℝ) := (x^2 - y^2)^2 * (x^2 + y^2)^k

/-- The simultaneous orthogonal change of the two color coordinates. -/
theorem hadamard (k : ℕ) (x y c : ℝ) (hc : 2 * c^2 = 1) :
    W k (c*(x+y)) (c*(x-y)) = W k x y ∧
    T k (c*(x+y)) (c*(x-y)) = W k x y - T k x y := by
  have hp : (c*(x+y))^2 + (c*(x-y))^2 = x^2 + y^2 := by
    calc
      _ = (2*c^2)*(x^2+y^2) := by ring
      _ = _ := by rw [hc, one_mul]
  have hm : (c*(x+y))^2 - (c*(x-y))^2 = 2*x*y := by
    calc
      _ = (2*c^2)*(2*x*y) := by ring
      _ = _ := by rw [hc, one_mul]
  unfold W T
  rw [hp, hm, pow_add]
  constructor <;> ring

/-- Entrywise comparison after the orthogonal change of basis. -/
theorem rotated_bounds (w t l : ℝ) (ht : -w ≤ t) (ht' : t ≤ w)
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) :
    0 ≤ w-l*(w-t) ∧ w-l*(w-t) ≤ w := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ht hl,
      mul_le_mul_of_nonneg_right hl' (show 0 ≤ w by linarith)]
  · exact sub_le_self _ (mul_nonneg hl (sub_nonneg.mpr ht'))

/-- A finite set of ordered pairs of visits with two uniform marginals.
The two coordinates have the same mean z. -/
theorem recenter {α : Type*} (S : Finset α) (f g : α → ℝ) (z : ℝ)
    (hf : ∑ i ∈ S, f i = S.card * z)
    (hg : ∑ i ∈ S, g i = S.card * z) :
    (∑ i ∈ S, ((f i - z)/2) * ((g i - z)/2)) =
      ((∑ i ∈ S, f i * g i) - S.card * z^2)/4 := by
  simp_rw [show ∀ i, ((f i - z)/2) * ((g i - z)/2) =
      (f i * g i - f i * z - g i * z + z^2)/4 from fun i => by ring]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hf, hg,
      Finset.sum_const, nsmul_eq_mul]
  ring

noncomputable def arcsine (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4^k

theorem arcsine_step (k : ℕ) :
    (2*(k:ℝ)+2) * arcsine (k+1) = (2*(k:ℝ)+1) * arcsine k := by
  have h : ((k:ℝ)+1) * ((k+1).centralBinom : ℝ) =
      2 * (2*(k:ℝ)+1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold arcsine
  rw [pow_succ]
  field_simp
  linarith

/-- Mixed moments use half-indices, so A i j has 2i sign and 2j flip
insertions. Each of the two estimates is allowed a finite error. -/
theorem mixed_step (A B : ℕ → ℕ → ℝ) (e : ℝ)
    (symm : ∀ i j, A i j = A j i)
    (dual : ∀ i j, B i j = A j i - B j i)
    (bound : ∀ i j, A (i+1) j ≤ B i j + e)
    (i j : ℕ) :
    A (i+1) j + A i (j+1) ≤ A i j + 2*e := by
  linarith [symm i (j+1), dual j i, bound i j, bound j i]

theorem moment_bound (A B : ℕ → ℕ → ℝ) (e : ℝ) (he : 0 ≤ e)
    (empty : A 0 0 = 1)
    (symm : ∀ i j, A i j = A j i)
    (dual : ∀ i j, B i j = A j i - B j i)
    (bound : ∀ i j, A (i+1) j ≤ B i j + e)
    (radial : ∀ k : ℕ, (2*(k:ℝ)+1) * A k 1 = A (k+1) 0)
    (k : ℕ) :
    A k 0 ≤ arcsine k + 2*k*e := by
  induction k with
  | zero => simp [empty, arcsine, Nat.centralBinom]
  | succ k ih =>
    have h := mixed_step A B e symm dual bound k 0
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(k:ℝ)+1 by positivity)
    have hi := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2*(k:ℝ)+1 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ)+2 by positivity)
    rw [Nat.cast_succ]
    nlinarith [arcsine_step k, radial k,
      show 0 ≤ (k:ℝ)*e by positivity]

/-- Constant from the distance trial vector, with q=d-1. -/
theorem trial_cost (d : ℝ) (hd : 2 < d) :
    (d-1)/(d-2) * ((d-2)/d^2) + (d-1)^2/d^2 = (d-1)/d := by
  have hd' : 0 < d := by linarith
  have hq : 0 < d-2 := by linarith
  field_simp
  ring

end IceEntropy.EulerianSmoothing
