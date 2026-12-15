module

public import IceEntropy.SkewNorm
public import IceEntropy.JensenInsertion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The matrix side of stacking-rigidity §4. Bound the trace of a periodic
array of signed insertions, then take the volume limit. Here K is one
two-layer block. For the cubic word it is the square of the transfer.
We allow different local tests on the same transverse slice. There is
no independence assumption for the spatial locations.
-/

public section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace IceEntropy.SeamPressure

noncomputable section
variable {n ι : Type*} [Fintype n] [DecidableEq n]

theorem entry (K : Matrix n n ℝ) (i j : n) : |K i j| ≤ ‖K‖ := by
  let e : EuclideanSpace ℝ n := EuclideanSpace.single j 1
  have h := (PiLp.norm_apply_le
    ((EuclideanSpace.equiv n ℝ).symm (K *ᵥ e.ofLp)) i).trans (K.l2_opNorm_mulVec e)
  simpa [e, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Real.norm_eq_abs, Matrix.col] using h

theorem trace_le (K : Matrix n n ℝ) : K.trace ≤ Fintype.card n * ‖K‖ := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => K i i) ‖K‖
    (fun i _ => (le_abs_self _).trans (entry K i i))
  simpa [Matrix.trace, nsmul_eq_mul] using h

def insertions (C : ι → Matrix n n ℝ) (w : List ι) (t : ℝ) : Matrix n n ℝ :=
  (w.map fun i => (1 : Matrix n n ℝ) + t • C i).prod

theorem insertions_le (C : ι → Matrix n n ℝ)
    (skew : ∀ i, (C i)ᴴ = -C i) (hc : ∀ i, ‖C i‖ ≤ 1) (w : List ι) (t : ℝ) :
    ‖insertions C w t‖ ≤ Real.exp (w.length * (t^2/2)) := by
  have a : ‖insertions C w t‖ ^ 2 ≤ (1+t^2)^w.length := by
    simpa only [insertions, List.map_const', List.prod_replicate] using
      IceWord.norm_sq_prod_one_add_skew_le C skew hc (fun _ => t) w
  have h : 1+t^2 ≤ Real.exp (t^2) := by simpa [add_comm] using Real.add_one_le_exp (t^2)
  have b := a.trans (pow_le_pow_left₀ (by positivity) h w.length)
  rw [← Real.exp_nat_mul, show (w.length : ℝ)*t^2 = 2*(w.length*(t^2/2)) by ring,
      two_mul, Real.exp_add] at b
  exact le_of_sq_le_sq (by simpa only [sq] using b) (Real.exp_pos _).le

def testTrace (K : Matrix n n ℝ) (C : ι → Matrix n n ℝ)
    (w : List ι) (r : ℕ) (t : ℝ) : ℝ :=
  ((insertions C w t * K)^r).trace

variable [Nonempty n]

/-- No commutation of different tests, or of the tests with K, is needed. -/
theorem trace_upper (K : Matrix n n ℝ) (L : ℝ) (hK : ‖K‖ ≤ Real.exp L)
    (C : ι → Matrix n n ℝ) (skew : ∀ i, (C i)ᴴ = -C i)
    (hc : ∀ i, ‖C i‖ ≤ 1) (w : List ι) (r : ℕ) (t : ℝ) :
    testTrace K C w r t ≤
      Real.exp (Real.log (Fintype.card n) + ↑r * (↑w.length * (t^2/2) + L)) := by
  rw [Real.exp_add, Real.exp_log (by positivity : 0 < (Fintype.card n : ℝ)),
      Real.exp_nat_mul, Real.exp_add]
  apply (trace_le _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_pow_le _ _).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (insertions_le C skew hc w t) hK (norm_nonneg _) (Real.exp_pos _).le)

theorem trace_gain (K : Matrix n n ℝ) (L : ℝ) (hK : ‖K‖ ≤ Real.exp L)
    (C : ι → Matrix n n ℝ) (skew : ∀ i, (C i)ᴴ = -C i)
    (hc : ∀ i, ‖C i‖ ≤ 1) (w : List ι) (r : ℕ) (t Z η B : ℝ)
    (hl : Real.exp Z * Real.exp (↑r * ↑w.length * (t*η-t^2*B^2)) ≤
      testTrace K C w r t) :
    Z + ↑r * ↑w.length * (t*η-(B^2+1/2)*t^2) ≤ Real.log (Fintype.card n) + ↑r*L := by
  have h := hl.trans (trace_upper K L hK C skew hc w r t)
  rw [← Real.exp_add, Real.exp_le_exp] at h
  linarith only [h]

/-- A single sufficiently small t works for the entire exhaustion. -/
theorem small_strength {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ t : ℝ, 0 < t ∧ t*B ≤ 1/2 ∧ 0 < t*η-(B^2+1/2)*t^2 := by
  obtain ⟨t, ht, h⟩ := exists_between
    (show 0 < min (1/(2*(B+1))) (η/(B^2+1/2)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂
  refine ⟨t,ht,by linarith,?_⟩
  linarith only [mul_lt_mul_of_pos_left h₂ ht]

theorem strict_limit {S T freq : ℕ → ℝ} {s t β η B : ℝ}
    (hS : Tendsto S atTop (𝓝 s)) (hT : Tendsto T atTop (𝓝 t))
    (hd : ∀ᶠ n in atTop, β ≤ freq n) (hβ : 0 < β) (hη : 0 < η) (hB : 0 ≤ B)
    (ha : ∀ x : ℝ, 0 < x → x*B ≤ 1/2 →
      ∀ᶠ n in atTop, S n + freq n * (x*η-(B^2+1/2)*x^2) ≤ T n) :
    s < t := by
  obtain ⟨x,hx,hx',hg⟩ := small_strength hη hB
  have hl := hS.add_const (β*(x*η-(B^2+1/2)*x^2))
  apply lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hβ hg))
  apply le_of_tendsto_of_tendsto hl hT
  filter_upwards [hd,ha x hx hx'] with n hn hk
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hn hg.le) (S n)).trans hk


/-- A finite array of disjoint insertions. The representation identity
is the graphical change of variables of SR §4. The normalizations cancel
the same bulk scalar from both log rates.
The dimensions need not stay fixed along the exhaustion. -/
structure ArrayData (η B : ℝ) where
  d : ℕ
  m : ℕ
  r : ℕ
  c : ℕ
  volume : ℝ
  pos : 0 < volume
  K : Matrix (Fin (d+1)) (Fin (d+1)) ℝ
  L : ℝ
  Z : ℝ
  upper : ‖K‖ ≤ Real.exp L
  C : Fin m → Matrix (Fin (d+1)) (Fin (d+1)) ℝ
  skew : ∀ i, (C i)ᴴ = -C i
  contraction : ∀ i, ‖C i‖ ≤ 1
  p : Fin c → ℝ
  prob : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1
  f : (Fin r × Fin m) → Fin c → ℝ
  bounded : ∀ i x, |f i x| ≤ B
  mean : ∀ i, η ≤ ∑ x, p x * f i x
  repr : ∀ t : ℝ, testTrace K C (List.finRange m) r t =
    Real.exp Z * ∑ x, p x * ∏ i, (1+t*f i x)

variable {η B : ℝ}

namespace ArrayData

def lowerRate (a : ArrayData η B) := a.Z/a.volume

def upperRate (a : ArrayData η B) :=
  (Real.log (a.d+1 : ℝ) + ↑a.r*a.L)/a.volume

def frequency (a : ArrayData η B) := ↑a.r * ↑a.m/a.volume

theorem gain (a : ArrayData η B) (t : ℝ) (ht : 0 < t) (hs : t*B ≤ 1/2) :
    a.lowerRate + a.frequency * (t*η-(B^2+1/2)*t^2) ≤ a.upperRate := by
  have h := JensenInsertion.exp_le_expected_prod a.p a.prob a.mass a.f
    a.bounded a.mean ht hs
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  have hl : Real.exp a.Z *
        Real.exp (↑a.r * ↑(List.finRange a.m).length * (t*η-t^2*B^2)) ≤
      testTrace a.K a.C (List.finRange a.m) a.r t := by
    rw [a.repr, List.length_finRange]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hg := trace_gain a.K a.L a.upper a.C a.skew a.contraction
    (List.finRange a.m) a.r t a.Z η B hl
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, List.length_finRange] at hg
  unfold upperRate lowerRate frequency
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right hg a.pos.le

end ArrayData

/-- A positive-density contrast separates the limiting rates strictly. -/
theorem of_arrays {s t β : ℝ} (a : ℕ → ArrayData η B)
    (hs : Tendsto (fun n => (a n).lowerRate) atTop (𝓝 s))
    (ht : Tendsto (fun n => (a n).upperRate) atTop (𝓝 t))
    (hd : ∀ᶠ n in atTop, β ≤ (a n).frequency)
    (hβ : 0 < β) (hη : 0 < η) (hB : 0 ≤ B) : s < t :=
  strict_limit hs ht hd hβ hη hB fun x hx hx' =>
    Eventually.of_forall fun n => (a n).gain x hx hx'

end
end IceEntropy.SeamPressure
