import Mathlib

namespace Ha7

open scoped NNReal
noncomputable section

/-- Nonnegative weights after summing over marks, or weights on marked objects. -/
def mass {ι : Type*} (w : ι → ℝ≥0) (s : Finset ι) : ℝ :=
  ∑ x ∈ s, (w x : ℝ)

/-- The probability of the empty middle wall under the merged-box law. -/
def wallProb {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (wall : Finset ι) : ℝ :=
  mass w wall / mass w Finset.univ

/-- The two geometry inputs identify the restricted sums with the products of
two child boxes. Use physical (unscaled) weights, including both Ih penalties. -/
theorem wallLogRatio {H C : Type*} [Fintype H] [Fintype C]
    (h : H → ℝ≥0) (c : C → ℝ≥0) (eh : Finset H) (ec : Finset C)
    (sh sc : ℝ) (hsh : 0 < sh) (hsc : 0 < sc)
    (hglue : mass h eh = sh ^ 2) (cglue : mass c ec = sc ^ 2)
    (hpos : 0 < mass h Finset.univ) (cpos : 0 < mass c Finset.univ) :
    Real.log (mass h Finset.univ / mass c Finset.univ) - 2 * Real.log (sh / sc) =
      Real.log (wallProb c ec) - Real.log (wallProb h eh) := by
  unfold wallProb
  rw [hglue, cglue, Real.log_div hpos.ne' cpos.ne',
    Real.log_div hsh.ne' hsc.ne', Real.log_div (pow_ne_zero 2 hsc.ne') cpos.ne',
    Real.log_div (pow_ne_zero 2 hsh.ne') hpos.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Exact accumulated signed change in log ratio per seed, with 2^j seeds
in each box at level j. All interface states have already been summed. -/
theorem dyadicIdentity (a gain : ℕ → ℝ) (step : ∀ i, a (i+1) - 2*a i = gain i)
    (j : ℕ) :
    a j / 2^j = a 0 + ∑ i ∈ Finset.range j, gain i / 2^(i+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← step j, pow_succ]
    field_simp
    ring

/-- A loss budget for any finite number of mergers. -/
theorem dyadicBudget (a loss : ℕ → ℝ) (j : ℕ)
    (step : ∀ i < j, -loss i ≤ a (i+1) - 2*a i) :
    a 0 - (∑ i ∈ Finset.range j, loss i / 2^(i+1)) ≤ a j / 2^j := by
  rw [dyadicIdentity a (fun i => a (i+1) - 2*a i) (fun _ => rfl) j]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (step i (Finset.mem_range.mp hi)) (by positivity)

/-- If partial weighted losses never spend more than the seed surplus, the
screened ratio has nonnegative log at every level. -/
theorem paidBudget (a loss : ℕ → ℝ)
    (step : ∀ i, -loss i ≤ a (i+1) - 2*a i)
    (paid : ∀ j, (∑ i ∈ Finset.range j, loss i / 2^(i+1)) ≤ a 0) (j : ℕ) :
    0 ≤ a j := by
  have h := dyadicBudget a loss j (fun i _ => step i)
  have hn : 0 ≤ a j / 2^j := le_trans (sub_nonneg.mpr (paid j)) h
  simpa using (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp hn

/-- Ha-6 counts in units of 2^(-72); the Ih subtraction halves the two
fillings of the prescribed mark pattern. The geometry and counts are inputs. -/
theorem seedRatio :
    ((25164609010046970708171810895036416 - 2^66 : ℚ) /
      25152234659169950418683304804876288 =
      22887078566824945411277 / 22875824160264483378963) ∧
    (1 : ℚ) < 22887078566824945411277 / 22875824160264483378963 := by
  constructor <;> norm_num

/-- Using the independently counted raw merged mass, each single-screen
hit and their joint hit (in units of 2^(-180)), certify that the first
wall release increases the log ratio per seed. -/
theorem verticalRelease :
    let rawH : ℚ := 105726124348232369940062689912473362670327942995417095506350613779350682496229894520832
    let rawC : ℚ := 105510861929761424813723322090417387905838636759081803375036458574498272255669602091008
    let singleHit : ℚ := 599232172375303788994825812832598837478467332537902168805308882260852736
    let jointHit : ℚ := 3397803190103500691638006807737223603791243971113978429440
    let merged := (rawH - (singleHit + singleHit) / 2 + jointHit / 4) / rawC
    let seed : ℚ := 22887078566824945411277 / 22875824160264483378963
    merged = 251384084921318514334269090943635028752239548154431 /
             250872257343993507964070420420394343480338014236308 ∧
    1001054/1000000 < merged / seed^2 ∧ merged / seed^2 < 1001056/1000000 := by
  norm_num

/-- A transverse first merger of two original seeds, separate from the
vertical experiment. Its merged ratio is input by exact enumeration. -/
theorem transverseRelease :
    let merged : ℚ := 39075859248032742686577145257658611010857296193728944383397 /
                      39012106123423845436474227478758785915920907896190118151620
    let seed : ℚ := 22887078566824945411277 / 22875824160264483378963
    1000649/1000000 < merged / seed^2 := by
  norm_num

end
end Ha7
