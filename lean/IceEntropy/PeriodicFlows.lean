module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Finite inequalities used in the two periodic-flow manuscripts.
The entropy limits, weak convergence and probability arguments are
outside this file. -/

public section
namespace IceEntropy.PeriodicFlows

/-- Lower bound on the slack of one signed incidence in a free cut. -/
theorem cutMargin (c f δ a : ℝ) (hf : δ ≤ f) (hc : f ≤ c-δ) :
    δ * |a| ≤ c * max a 0 - a*f := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h, max_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left hc h]
  · rw [abs_of_nonpos h, max_eq_right h]
    nlinarith [mul_le_mul_of_nonpos_left hf h]

/-- In the cut test the error term is the sum of the divergence errors
over the selected vertices. A negative test requires it to outweigh all
positive slack on the middle band. -/
theorem cutFailure {ι : Type*} (E : Finset ι) (c err : ℝ)
    (f a δ : ι → ℝ) (lo : ∀ e ∈ E, δ e ≤ f e)
    (hi : ∀ e ∈ E, f e ≤ c-δ e)
    (neg : err + ∑ e ∈ E, (c * max (a e) 0 - a e * f e) < 0) :
    ∑ e ∈ E, δ e * |a e| < -err := by
  have h := Finset.sum_le_sum (s := E) (fun i hi' =>
    cutMargin c (f i) (δ i) (a i) (lo i hi') (hi i hi'))
  linarith

/-- The normalized change of divergence for a cutoff blend. -/
theorem blend (outF outH : ℝ) {ι : Type*} (I : Finset ι)
    (f h w : ι → ℝ) (w₀ : ℝ)
    (div : outF - ∑ i ∈ I, f i = outH - ∑ i ∈ I, h i) :
    w₀ * (outF-outH) - ∑ i ∈ I, w i * (f i-h i) =
      ∑ i ∈ I, (w₀ - w i) * (f i-h i) := by
  have he : outF - outH = ∑ i ∈ I, (f i - h i) := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [he,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

/-- Local replacement raises the variational objective when p is small
enough and the false-positive frequency q is at most up. -/
theorem entropyGain (u p q k : ℝ) (hu : 0 < u) (hp : 0 < p)
    (hp' : p < 1) (hq : q ≤ u*p) (cost : k + 2 * Real.log 2 < -Real.log p) :
    0 < u * (-(p * Real.log p) - (1-p)*Real.log (1-p)) -
      (u*p+q)*Real.log 2 - k*u*p := by
  have hn := Real.log_nonpos (sub_nonneg.mpr hp'.le) (sub_le_self (1:ℝ) hp.le)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp'.le) hn
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hu.le h₁
  have h₃ := mul_le_mul_of_nonneg_right hq (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have h₄ := mul_lt_mul_of_pos_left cost (mul_pos hu hp)
  linarith

/-- A finite normal-flux saturation identity with nonnegative deficits. -/
theorem faceForced {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hf : ∀ i ∈ S, f i ≤ 1)
    (cal : ∑ i ∈ S, w i * (1-f i) = 0) :
    ∀ i ∈ S, f i = 1 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (hw i hi).le (sub_nonneg.mpr (hf i hi)))).mp cal
  intro i hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (h i hi)).resolve_left (hw i hi).ne')).symm

/-- A short integer certificate for the logarithmic estimate. -/
theorem tilePowers : (6:ℕ)^29 < 1681^7 := by
  decide

/-- In PF's dimer example the entropy bound forces interior volume
strictly above one part in two hundred. -/
theorem interiorFraction (u : ℝ)
    (lb : (125:ℝ)/128 * (Real.log 1681 / 12) ≤
      (1-u) * (Real.log 6 / 3) + u * Real.log 6) :
    1/200 < u := by
  have h : (6:ℝ)^29 < 1681^7 := by
    exact_mod_cast tilePowers
  have ht := Real.log_lt_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at ht
  norm_num at ht
  by_contra! hn
  have hlog : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hn hlog]

end IceEntropy.PeriodicFlows
