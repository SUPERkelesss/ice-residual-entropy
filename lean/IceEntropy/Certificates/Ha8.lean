import Mathlib

open scoped NNReal Matrix

namespace Ha8

variable {ι : Type*} [Fintype ι]

/-- Every entry of the transfer is nonnegative, including on a reducible sector. -/
theorem transferMono (T : Matrix ι ι ℝ≥0) {x y : ι → ℝ≥0} (h : x ≤ y) :
    T *ᵥ x ≤ T *ᵥ y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) zero_le

variable [DecidableEq ι]

/-- One-sided, componentwise lower certificate with a specified input vector.
The input may first be propagated through a fixed number of end layers. -/
theorem lowerPower (T : Matrix ι ι ℝ≥0) (x v : ι → ℝ≥0) (a l : ℝ≥0)
    (initial : a • v ≤ x) (step : l • v ≤ T *ᵥ v) (n : ℕ) :
    (a*l^n) • v ≤ T^n *ᵥ x := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    calc
      (a*l^(n+1)) • v = (a*l^n) • (l • v) := by
        rw [smul_smul, pow_succ, mul_assoc]
      _ ≤ (a*l^n) • (T *ᵥ v) := fun i => mul_le_mul_of_nonneg_left (step i) zero_le
      _ = T *ᵥ ((a*l^n) • v) := (Matrix.mulVec_smul _ _ _).symm
      _ ≤ T *ᵥ (T^n *ᵥ x) := transferMono T ih
      _ = T^(n+1) *ᵥ x := by rw [Matrix.mulVec_mulVec, pow_succ']

/-- Upper certificate with the same endpoint and normalization convention. -/
theorem upperPower (T : Matrix ι ι ℝ≥0) (x v : ι → ℝ≥0) (a u : ℝ≥0)
    (initial : x ≤ a • v) (step : T *ᵥ v ≤ u • v) (n : ℕ) :
    T^n *ᵥ x ≤ (a*u^n) • v := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    calc
      T^(n+1) *ᵥ x = T *ᵥ (T^n *ᵥ x) := by rw [Matrix.mulVec_mulVec, pow_succ']
      _ ≤ T *ᵥ ((a*u^n) • v) := transferMono T ih
      _ = (a*u^n) • (T *ᵥ v) := Matrix.mulVec_smul _ _ _
      _ ≤ (a*u^n) • (u • v) := fun i => mul_le_mul_of_nonneg_left (step i) zero_le
      _ = (a*u^(n+1)) • v := by rw [smul_smul, pow_succ, mul_assoc]

/-- Pinned terminal count after a finite bridge. Taking a column of B keeps
the terminal mask fixed. Reading coordinate i keeps the initial mask fixed. -/
theorem pinnedLower (T B : Matrix ι ι ℝ≥0) (v : ι → ℝ≥0) (a l : ℝ≥0)
    (i k : ι) (bridge : a • v ≤ B.col k) (step : l • v ≤ T *ᵥ v) (n : ℕ) :
    a*l^n*v i ≤ (T^n * B) i k := by
  exact lowerPower T (B.col k) v a l bridge step n i

theorem pinnedUpper (T B : Matrix ι ι ℝ≥0) (v : ι → ℝ≥0) (a u : ℝ≥0)
    (i k : ι) (bridge : B.col k ≤ a • v) (step : T *ᵥ v ≤ u • v) (n : ℕ) :
    (T^n * B) i k ≤ a*u^n*v i := by
  exact upperPower T (B.col k) v a u bridge step n i

/-- Matrix powers applied to a pinned column count concatenated paths. -/
theorem columnPower (T : Matrix ι ι ℝ≥0) (k : ι) (a b : ℕ) :
    T^a *ᵥ (T^b).col k = (T^(a+b)).col k := by
  rw [pow_add]
  rfl

/-- The lower test on the third zero-terminal column propagates to the fifth,
the raw count for two seeds. -/
theorem warmLower (T : Matrix ι ι ℝ≥0) (k : ι) (l : ℝ≥0)
    (step : l • (T^3).col k ≤ (T^4).col k) :
    l • (T^5).col k ≤ T *ᵥ (T^5).col k := by
  have h := transferMono (T^2) step
  rw [Matrix.mulVec_smul, columnPower, columnPower] at h
  have heq := columnPower T k 1 5
  simpa only [pow_one] using h.trans_eq heq.symm

theorem warmUpper (T : Matrix ι ι ℝ≥0) (k : ι) (u : ℝ≥0)
    (step : (T^4).col k ≤ u • (T^3).col k) :
    T *ᵥ (T^5).col k ≤ u • (T^5).col k := by
  have h := transferMono (T^2) step
  rw [Matrix.mulVec_smul, columnPower, columnPower] at h
  have heq := columnPower T k 1 5
  simpa only [pow_one] using heq.trans_le h

/-- Bounds for the zero-to-zero mass with m = n+2 seeds, after the first
five two-layer transfers. One more seed consumes three transfers. -/
theorem pinnedColumnBounds (H C : Matrix ι ι ℝ≥0) (k : ι) (l u : ℝ≥0)
    (lower : l • (H^3).col k ≤ (H^4).col k)
    (upper : (C^4).col k ≤ u • (C^3).col k) (n : ℕ) :
    l^(3*n) * (H^5) k k ≤ (H^(3*n+5)) k k ∧
    (C^(3*n+5)) k k ≤ u^(3*n) * (C^5) k k := by
  have h := pinnedLower H (H^5) ((H^5).col k) 1 l k k (by simp)
    (warmLower H k l lower) (3*n)
  have c := pinnedUpper C (C^5) ((C^5).col k) 1 u k k (by simp)
    (warmUpper C k u upper) (3*n)
  simpa [pow_add, Matrix.col] using And.intro h c

/-- Combine the raw pinned-column bounds, two-seed baseline and per-screen
retention p into a single lower envelope. Written as a cross-product so that
the proof works even for sectors with zero diagonal entry. -/
theorem screenedEnvelope (H C : Matrix ι ι ℝ≥0) (k : ι)
    (l u p seed growth : ℝ≥0) (z : ℕ → ℝ≥0)
    (lower : l • (H^3).col k ≤ (H^4).col k)
    (upper : (C^4).col k ≤ u • (C^3).col k)
    (retained : ∀ n, p^(n+2)*(H^(3*n+5)) k k ≤ z (n+2))
    (base : seed*growth*(C^5) k k ≤ p^2*(H^5) k k)
    (rate : growth*u^3 ≤ p*l^3) (n : ℕ) :
    seed*growth^(n+1)*(C^(3*n+5)) k k ≤ z (n+2) := by
  obtain ⟨h, c⟩ := pinnedColumnBounds H C k l u lower upper n
  calc
    _ ≤ seed*growth^(n+1)*(u^(3*n)*(C^5) k k) :=
      mul_le_mul_of_nonneg_left c zero_le
    _ = (seed*growth*(C^5) k k)*(growth*u^3)^n := by
      rw [mul_pow, pow_mul, pow_succ]; ring
    _ ≤ (p^2*(H^5) k k)*(p*l^3)^n := by gcongr
    _ = p^(n+2)*(l^(3*n)*(H^5) k k) := by
      rw [mul_pow, pow_mul, pow_add]; ring
    _ ≤ p^(n+2)*(H^(3*n+5)) k k := mul_le_mul_of_nonneg_left h zero_le
    _ ≤ z (n+2) := retained n

/-- Exact numerical inequalities feeding the envelope. The raw endpoint and
third/fourth column counts are certified by separate integer transfers. -/
theorem physicalConstants :
    let p : ℚ := 1 - 2^66 / 25164609010046970708171810895036416
    let seed : ℚ := 22887078566824945411277 / 22875824160264483378963
    let u : ℚ := 1612792*10^11
    let l : ℚ := 1613609*10^11
    let h : ℚ := 105726124348232369940062689912473362670327942995417095506350613779350682496229894520832
    let c : ℚ := 105510861929761424813723322090417387905838636759081803375036458574498272255669602091008
    0 < p ∧ seed*(2003/2000)*c < p^2*h ∧ (2003/2000)*u^3 < p*l^3 := by
  norm_num

end Ha8
