module

public import IceEntropy.CornerScaling

/-! Factorial blow-up at the left endpoint of a tent in PC §4.
Negation lets the increasing family use the decreasing scaling theory. -/

@[expose] public section
namespace IceEntropy.TentLimit
open CornerScaling Filter Topology
noncomputable section

def limit (H : Height) : Height := -limitHeight (-H)

variable {H : Height} (ha : Decreasing (-H))
  (hu : ∀ x z, 0 ≤ z → H x z ≤ max x 0 / 2)

private theorem ramp (x : ℝ) (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * (max (x/n) 0 / 2) = max x 0 / 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc,mul_max_of_nonneg _ _ hp.le,mul_div_cancel₀ _ hp.ne',mul_zero]

include hu in
theorem dilation_upper (x z : ℝ) (hz : 0 ≤ z) (n : ℕ) (hn : 0 < n) :
    dilation H n x z ≤ max x 0 / 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left (hu (x/n) (z/n) (div_nonneg hz hp.le)) hp.le).trans_eq
    (ramp x n hn)

include ha hu

theorem neg_converges : Converges (-H) (limitHeight (-H)) := by
  intro x z hz
  have anti : Antitone (fun n => dilation (-H) (Nat.factorial n) x z) :=
    fun i j hij => ha x z hz _ _ (Nat.factorial_pos i) (Nat.factorial_pos j)
      (Nat.factorial_dvd_factorial hij)
  apply tendsto_atTop_ciInf anti
  refine ⟨-(max x 0 / 2), ?_⟩
  rintro _ ⟨i,rfl⟩
  simpa only [dilation,Pi.neg_apply,mul_neg] using
    neg_le_neg (dilation_upper hu x z hz _ (Nat.factorial_pos i))

theorem converges : Converges H (limit H) := by
  intro x z hz
  simpa only [limit,dilation,Pi.neg_apply,mul_neg,neg_neg] using
    (neg_converges ha hu x z hz).neg

theorem nonneg (hn : ∀ x z, 0 ≤ z → 0 ≤ H x z) (s : ℝ) : 0 ≤ limit H s 1 := by
  apply ge_of_tendsto (converges ha hu s 1 zero_le_one)
  filter_upwards with n
  exact mul_nonneg (Nat.cast_nonneg _) (hn _ _ (div_nonneg zero_le_one (Nat.cast_nonneg _)))

theorem bounds (ht : ∃ r : ℝ, 0 < r ∧ ∀ x, |x| < r → H x 0 = max x 0 / 2)
    (hv : ∀ x z, 0 ≤ z → H x 0 - z/2 ≤ H x z) (s : ℝ) :
    max s 0 / 2 - 1/2 ≤ limit H s 1 ∧ limit H s 1 ≤ max s 0 / 2 := by
  have hc := converges ha hu s 1 zero_le_one
  refine ⟨ge_of_tendsto hc ?_,le_of_tendsto hc
    (.of_forall fun n => dilation_upper hu s 1 zero_le_one _ (Nat.factorial_pos n))⟩
  obtain ⟨r,hr,h⟩ := ht
  have hs := (tendsto_const_div_atTop_nhds_zero_nat s).comp factorial_tendsto_atTop
  filter_upwards [hs.abs.eventually_lt_const (by simpa using hr : |(0:ℝ)| < r)] with n hn
  let k := Nat.factorial n
  have hk : (0:ℝ) < k := by unfold k; exact_mod_cast Nat.factorial_pos n
  have lo := mul_le_mul_of_nonneg_left
    (hv (s/k) (1/k) (div_nonneg zero_le_one hk.le)) hk.le
  rw [h (s/k) hn,mul_sub,ramp s k (Nat.factorial_pos n),← mul_div_assoc,
    mul_div_cancel₀ _ hk.ne'] at lo
  exact lo

theorem homogeneous (hr : RayContinuous (limit H)) (x z : ℝ) (hz : 0 < z) :
    limit H x z = z * limit H (x/z) 1 := by
  have hr' : RayContinuous (limitHeight (-H)) := by
    intro y t ht
    simpa only [limit,Pi.neg_def,neg_neg] using (hr y t ht).neg
  have e := CornerScaling.homogeneous ha (neg_converges ha hu) hr' (x/z) 1 zero_le_one z hz
  rw [mul_div_cancel₀ _ hz.ne',mul_one] at e
  simp only [limit,Pi.neg_apply,e,mul_neg]

end
end IceEntropy.TentLimit
