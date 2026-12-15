module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section
namespace IceEntropy.JensenInsertion

open Real Finset

/-- Along the segment from zero to x the derivative of the gap is nonnegative. -/
theorem log_one_add_lower (x : ℝ) (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 ≤ log (1 + x) := by
  let g := fun s : ℝ => log (1 + s * x) - (s * x - (s * x) ^ 2)
  let d := fun s : ℝ => x / (1 + s * x) - (x - 2 * (s * x) * x)
  have low (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : -(1 / 2) ≤ s * x := by
    nlinarith [hs.1, hs.2, (abs_le.mp hx).1]
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (d s) s := by
    have h : HasDerivAt (fun u : ℝ => u * x) x s := by
      simpa using (hasDerivAt_id' s).mul_const x
    have hn : 1 + s * x ≠ 0 := by linarith [low s hs]
    simpa [g, d] using! ((h.const_add 1).log hn).sub (h.sub (h.pow 2))
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Set.Ioo_subset_Icc_self hy))
  have hp : 0 ≤ d s := by
    have hl := low s (Set.Ioo_subset_Icc_self hs)
    have hn : 0 < 1 + s * x := by linarith
    apply nonneg_of_mul_nonneg_left _ hn
    have eq : d s * (1 + s * x) = s * x ^ 2 * (1 + 2 * (s * x)) := by
      unfold d
      rw [sub_mul, div_mul_cancel₀ _ hn.ne']
      ring
    rw [eq]
    exact mul_nonneg (mul_nonneg hs.1.le (sq_nonneg _)) (by linarith)
  rw [he] at hp
  simpa [g, sub_nonneg] using hp

/-- A common lower bound on each mean suffices, without independence. -/
theorem exp_le_expected_prod {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (f : ι → Ω → ℝ) {B η t : ℝ} (hb : ∀ i x, |f i x| ≤ B)
    (hm : ∀ i, η ≤ ∑ x, p x * f i x) (ht : 0 < t) (hsmall : t * B ≤ 1 / 2) :
    exp (Fintype.card ι * (t * η - t ^ 2 * B ^ 2)) ≤
      ∑ x, p x * ∏ i, (1 + t * f i x) := by
  let L := fun i x => log (1 + t * f i x)
  have bound (i : ι) (x : Ω) : |t * f i x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hb i x) ht.le).trans hsmall
  have single (i : ι) : t * η - t ^ 2 * B ^ 2 ≤ ∑ x, p x * L i x := by
    calc
      _ ≤ t * (∑ x, p x * f i x) - t ^ 2 * B ^ 2 := by
        exact sub_le_sub (mul_le_mul_of_nonneg_left (hm i) ht.le) le_rfl
      _ = ∑ x, p x * (t * f i x - t ^ 2 * B ^ 2) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, mul_sum]
        congr 1
        exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_trans ?_
          (log_one_add_lower _ (bound i x))) (hp x)
        rw [mul_pow]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2
        rw [sq_abs] at h
        exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg t))
  let S := fun x => ∑ i, L i x
  have hm' : Fintype.card ι * (t * η - t ^ 2 * B ^ 2) ≤ ∑ x, p x * S x := by
    unfold S
    simp_rw [mul_sum]
    rw [sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => single i)
  refine (exp_le_exp.mpr hm').trans ?_
  have hj := convexOn_exp.map_sum_le (fun x _ => hp x) hs
    (fun x _ => Set.mem_univ (S x))
  simp only [smul_eq_mul] at hj
  refine hj.trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  unfold S
  rw [exp_sum]
  congr 1
  refine prod_congr rfl fun i _ => exp_log ?_
  linarith [(abs_le.mp (bound i x)).1]

end IceEntropy.JensenInsertion
