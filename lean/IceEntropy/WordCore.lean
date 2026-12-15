module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Perron root of a word in a nonnegative matrix and its transpose

For a nonnegative square matrix `A` with strictly positive right and left Perron vectors
`A r = ρ r`, `l A = ρ l`, every product `W` of `L` factors, each equal to `A` or `Aᵀ`,
satisfies `F (W x) ≥ ρ ^ L * F x` for the weighted geometric mean `F x = ∏ x_i ^ (l_i r_i)`.
Consequently some row sum of `W ^ m` is at least `ρ ^ (L m)` for every `m`.

In the ice-rule application `A = K` is the layer transfer matrix: cubic ice is the word `K K ⋯ K`
and every other ice-I polytype is another word in `K`, `Kᵀ`.
-/

@[expose] public section
open Matrix Finset

namespace IceWord

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The logarithm of the weighted geometric mean with weights `π`. -/
noncomputable def logGeo (π x : n → ℝ) : ℝ := ∑ i, π i * Real.log (x i)

/-- Positive right and left Perron vectors of `A`, normalized by `∑ l i * r i = 1`. -/
structure PerronData (A : Matrix n n ℝ) where
  ρ : ℝ
  r : n → ℝ
  l : n → ℝ
  ρ_pos : 0 < ρ
  r_pos : ∀ i, 0 < r i
  l_pos : ∀ i, 0 < l i
  right : A *ᵥ r = ρ • r
  left : l ᵥ* A = ρ • l
  norm : ∑ i, l i * r i = 1

/-- The Perron weights `π i = l i * r i`. -/
def PerronData.π {A : Matrix n n ℝ} (P : PerronData A) : n → ℝ := fun i => P.l i * P.r i

/-- The same Perron data serves the transpose, with the two vectors exchanged. -/
def PerronData.transpose {A : Matrix n n ℝ} (P : PerronData A) : PerronData Aᵀ where
  ρ := P.ρ
  r := P.l
  l := P.r
  ρ_pos := P.ρ_pos
  r_pos := P.l_pos
  l_pos := P.r_pos
  right := by rw [Matrix.mulVec_transpose]; exact P.left
  left := by rw [Matrix.vecMul_transpose]; exact P.right
  norm := by simpa [mul_comm] using P.norm

omit [DecidableEq n] in
theorem PerronData.transpose_π {A : Matrix n n ℝ} (P : PerronData A) :
    P.transpose.π = P.π := by
  funext i; simp [PerronData.π, PerronData.transpose, mul_comm]

end IceWord

namespace IceWord

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- One step: `A` maps positive vectors to positive vectors, and
`log ρ + logGeo π x ≤ logGeo π (A x)` (Friedland–Karlin inequality). -/
theorem step (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (x : n → ℝ) (hx : ∀ i, 0 < x i) :
    (∀ i, 0 < (A *ᵥ x) i) ∧
      Real.log P.ρ + logGeo P.π x ≤ logGeo P.π (A *ᵥ x) := by
  classical
  have hρ := P.ρ_pos
  have hr := P.r_pos
  have hl := P.l_pos
  -- row-stochastic weights
  set w : n → n → ℝ := fun i j => A i j * P.r j / (P.ρ * P.r i) with hw
  have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j =>
    div_nonneg (mul_nonneg (hA i j) (hr j).le) (mul_pos hρ (hr i)).le
  have hrow : ∀ i, ∑ j, A i j * P.r j = P.ρ * P.r i := by
    intro i
    have := congrFun P.right i
    simpa [Matrix.mulVec, dotProduct] using this
  have hw_sum : ∀ i, ∑ j, w i j = 1 := by
    intro i
    simp only [hw]
    rw [← Finset.sum_div, hrow i, div_self (mul_pos hρ (hr i)).ne']
  have hcol : ∀ j, ∑ i, P.l i * A i j = P.ρ * P.l j := by
    intro j
    have := congrFun P.left j
    simpa [Matrix.vecMul, dotProduct] using this
  set y : n → ℝ := fun j => x j / P.r j with hy
  have hy_pos : ∀ j, 0 < y j := fun j => div_pos (hx j) (hr j)
  -- (A x)_i = ρ r_i ∑_j w_ij y_j
  have hAx : ∀ i, (A *ᵥ x) i = P.ρ * P.r i * ∑ j, w i j * y j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, hw, hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hr j).ne'
    have h2 := (hr i).ne'
    have h3 := hρ.ne'
    field_simp
  have hsum_pos : ∀ i, 0 < ∑ j, w i j * y j := by
    intro i
    -- some weight is positive since they sum to one
    have : ∃ j, 0 < w i j := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have hz : ∑ j, w i j ≤ 0 := Finset.sum_nonpos fun j _ => h j
      rw [hw_sum i] at hz
      linarith
    obtain ⟨j0, hj0⟩ := this
    calc 0 < w i j0 * y j0 := mul_pos hj0 (hy_pos j0)
      _ ≤ ∑ j, w i j * y j :=
        Finset.single_le_sum (f := fun j => w i j * y j)
          (fun j _ => mul_nonneg (hw_nonneg i j) (hy_pos j).le) (Finset.mem_univ j0)
  have hpos : ∀ i, 0 < (A *ᵥ x) i := by
    intro i
    rw [hAx i]
    exact mul_pos (mul_pos hρ (hr i)) (hsum_pos i)
  refine ⟨hpos, ?_⟩
  -- Jensen for the logarithm
  have hjensen : ∀ i, ∑ j, w i j * Real.log (y j) ≤ Real.log (∑ j, w i j * y j) := by
    intro i
    have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := w i) (p := y) (fun j _ => hw_nonneg i j) (hw_sum i)
      (fun j _ => Set.mem_Ioi.mpr (hy_pos j))
    simpa [smul_eq_mul] using this
  have hlog : ∀ i, Real.log P.ρ + Real.log (P.r i) + ∑ j, w i j * Real.log (y j)
      ≤ Real.log ((A *ᵥ x) i) := by
    intro i
    rw [hAx i, Real.log_mul (mul_pos hρ (hr i)).ne' (hsum_pos i).ne',
      Real.log_mul hρ.ne' (hr i).ne']
    linarith [hjensen i]
  have hπ_nonneg : ∀ i, 0 ≤ P.π i := fun i => (mul_pos (hl i) (hr i)).le
  have hπ_sum : ∑ i, P.π i = 1 := P.norm
  -- column identity ∑_i π_i w_ij = π_j
  have hπw : ∀ j, ∑ i, P.π i * w i j = P.π j := by
    intro j
    have : ∀ i, P.π i * w i j = (P.l i * A i j) * (P.r j / P.ρ) := by
      intro i
      simp only [PerronData.π, hw]
      have h2 := (hr i).ne'
      have h3 := hρ.ne'
      field_simp
    simp only [this]
    rw [← Finset.sum_mul, hcol j]
    simp only [PerronData.π]
    field_simp
  have hylog : ∀ j, Real.log (y j) = Real.log (x j) - Real.log (P.r j) := fun j =>
    Real.log_div (hx j).ne' (hr j).ne'
  have hswap : ∑ i, P.π i * ∑ j, w i j * Real.log (y j)
      = ∑ j, P.π j * Real.log (y j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hπw j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmain : Real.log P.ρ + logGeo P.π x
      = ∑ i, P.π i * (Real.log P.ρ + Real.log (P.r i) + ∑ j, w i j * Real.log (y j)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    rw [hswap]
    simp only [logGeo, hylog, mul_sub, Finset.sum_sub_distrib]
    ring
  calc Real.log P.ρ + logGeo P.π x
      = ∑ i, P.π i * (Real.log P.ρ + Real.log (P.r i) + ∑ j, w i j * Real.log (y j)) := hmain
    _ ≤ ∑ i, P.π i * Real.log ((A *ᵥ x) i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i) (hπ_nonneg i)
    _ = logGeo P.π (A *ᵥ x) := rfl

end IceWord

namespace IceWord

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of a word: `true ↦ A`, `false ↦ Aᵀ`, multiplied from left to right. -/
def wordMat (A : Matrix n n ℝ) (w : List Bool) : Matrix n n ℝ :=
  (w.map fun b => if b then A else Aᵀ).prod

theorem wordMat_nil (A : Matrix n n ℝ) : wordMat A [] = 1 := rfl

theorem wordMat_cons (A : Matrix n n ℝ) (b : Bool) (w : List Bool) :
    wordMat A (b :: w) = (if b then A else Aᵀ) * wordMat A w := by
  simp [wordMat]

/-- Entries of a word in a nonnegative matrix are nonnegative. -/
theorem wordMat_nonneg (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (w : List Bool) :
    ∀ i j, 0 ≤ wordMat A w i j := by
  induction w with
  | nil =>
    intro i j
    rw [wordMat_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons b w ih =>
    intro i j
    rw [wordMat_cons, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (ih k j)
    cases b
    · simpa using hA k i
    · simpa using hA i k

/-- A word of length `L` multiplies the weighted geometric mean by at least `ρ ^ L`. -/
theorem word_step (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (w : List Bool) (x : n → ℝ) (hx : ∀ i, 0 < x i) :
    (∀ i, 0 < (wordMat A w *ᵥ x) i) ∧
      (w.length : ℝ) * Real.log P.ρ + logGeo P.π x ≤ logGeo P.π (wordMat A w *ᵥ x) := by
  induction w with
  | nil =>
    simp [wordMat_nil, hx]
  | cons b w ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hmul : wordMat A (b :: w) *ᵥ x
        = (if b then A else Aᵀ) *ᵥ (wordMat A w *ᵥ x) := by
      rw [wordMat_cons, Matrix.mulVec_mulVec]
    rw [hmul]
    have hlen : ((b :: w).length : ℝ) = (w.length : ℝ) + 1 := by
      simp
    rw [hlen]
    cases b
    · have hAT : ∀ i j, 0 ≤ Aᵀ i j := fun i j => hA j i
      obtain ⟨h1, h2⟩ := step Aᵀ hAT P.transpose _ hpos
      rw [P.transpose_π] at h2
      have hρ : P.transpose.ρ = P.ρ := rfl
      rw [hρ] at h2
      refine ⟨by simpa using h1, ?_⟩
      have h3 : logGeo P.π ((if false = true then A else Aᵀ) *ᵥ (wordMat A w *ᵥ x))
          = logGeo P.π (Aᵀ *ᵥ (wordMat A w *ᵥ x)) := by simp
      rw [h3]
      linarith
    · obtain ⟨h1, h2⟩ := step A hA P _ hpos
      refine ⟨by simpa using h1, ?_⟩
      have h3 : logGeo P.π ((if true = true then A else Aᵀ) *ᵥ (wordMat A w *ᵥ x))
          = logGeo P.π (A *ᵥ (wordMat A w *ᵥ x)) := by simp
      rw [h3]
      linarith

/-- Powers of a word. -/
theorem word_pow_step (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (w : List Bool) (x : n → ℝ) (hx : ∀ i, 0 < x i) (m : ℕ) :
    (∀ i, 0 < ((wordMat A w ^ m) *ᵥ x) i) ∧
      (m : ℝ) * ((w.length : ℝ) * Real.log P.ρ) + logGeo P.π x
        ≤ logGeo P.π ((wordMat A w ^ m) *ᵥ x) := by
  induction m with
  | zero => simp [hx]
  | succ m ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hmul : (wordMat A w ^ (m + 1)) *ᵥ x
        = wordMat A w *ᵥ ((wordMat A w ^ m) *ᵥ x) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hmul]
    obtain ⟨h1, h2⟩ := word_step A hA P w _ hpos
    refine ⟨h1, ?_⟩
    push_cast
    linarith

/-- **Main inequality.** For every word `w` in `A`, `Aᵀ` and every `m`, some row sum of
`(wordMat A w) ^ m` is at least `ρ ^ (|w| * m)`. -/
theorem exists_rowSum_ge (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (w : List Bool) (m : ℕ) :
    ∃ i, P.ρ ^ (w.length * m) ≤ ∑ j, (wordMat A w ^ m) i j := by
  classical
  obtain ⟨hpos, hle⟩ := word_pow_step A hA P w (fun _ => (1 : ℝ)) (fun _ => one_pos) m
  have hrow : ∀ i, ((wordMat A w ^ m) *ᵥ fun _ => (1 : ℝ)) i = ∑ j, (wordMat A w ^ m) i j := by
    intro i
    simp [Matrix.mulVec, dotProduct]
  have hzero : logGeo P.π (fun _ => (1 : ℝ)) = 0 := by simp [logGeo]
  rw [hzero, add_zero] at hle
  by_contra hcon
  have hlt : ∀ i, ∑ j, (wordMat A w ^ m) i j < P.ρ ^ (w.length * m) := by
    intro i
    by_contra h
    exact hcon ⟨i, not_lt.mp h⟩
  have hπ_pos : ∀ i, 0 < P.π i := fun i => mul_pos (P.l_pos i) (P.r_pos i)
  have hπ_sum : ∑ i, P.π i = 1 := P.norm
  have hne : (Finset.univ : Finset n).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hπ_sum
    exact zero_ne_one hπ_sum
  have hloglt : ∀ i, P.π i * Real.log (((wordMat A w ^ m) *ᵥ fun _ => (1 : ℝ)) i)
      < P.π i * ((m : ℝ) * ((w.length : ℝ) * Real.log P.ρ)) := by
    intro i
    refine mul_lt_mul_of_pos_left ?_ (hπ_pos i)
    have h1 := hpos i
    have h2 : ((wordMat A w ^ m) *ᵥ fun _ => (1 : ℝ)) i < P.ρ ^ (w.length * m) := by
      rw [hrow i]; exact hlt i
    have h3 := Real.log_lt_log h1 h2
    have h4 : Real.log (P.ρ ^ (w.length * m)) = (m : ℝ) * ((w.length : ℝ) * Real.log P.ρ) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h4] at h3
    exact h3
  have hsumlt : logGeo P.π ((wordMat A w ^ m) *ᵥ fun _ => (1 : ℝ))
      < ∑ i, P.π i * ((m : ℝ) * ((w.length : ℝ) * Real.log P.ρ)) :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ => hloglt i
  rw [← Finset.sum_mul, hπ_sum, one_mul] at hsumlt
  linarith

/-- The total entry sum of `(wordMat A w) ^ m` is at least `ρ ^ (|w| * m)`. For the cubic word
`A ^ L` the same quantity grows like `ρ ^ (L m)`, so no word has a smaller growth rate. -/
theorem total_ge (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (w : List Bool) (m : ℕ) :
    P.ρ ^ (w.length * m) ≤ ∑ i, ∑ j, (wordMat A w ^ m) i j := by
  classical
  obtain ⟨i0, hi0⟩ := exists_rowSum_ge A hA P w m
  -- entries of the power are nonnegative
  have hW := wordMat_nonneg A hA w
  have hpow : ∀ k : ℕ, ∀ i j, 0 ≤ (wordMat A w ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hW l j)
  calc P.ρ ^ (w.length * m) ≤ ∑ j, (wordMat A w ^ m) i0 j := hi0
    _ ≤ ∑ i, ∑ j, (wordMat A w ^ m) i j :=
      Finset.single_le_sum (f := fun i => ∑ j, (wordMat A w ^ m) i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hpow m i j) (Finset.mem_univ i0)

end IceWord
