module

public import IceEntropy.BulkRigidity
public import IceEntropy.PeriodicRate

/-!
Both weak extrema, for all nonempty periodic words, are the actual
three-dimensional limits of log counts on the two-in two-out networks.
There are no irreducibility or spectral assumptions on the finite widths.
-/

@[expose] public section
namespace IceEntropy.PeriodicExtrema
open ThermodynamicLimit BulkRigidity WordCycle FiniteRigidity
open Filter Topology
noncomputable section

def value (s : Bool) (v : List Bool) := entropy (pattern (s::v))

theorem value_limit (s : Bool) (v : List Bool) :
    Tendsto (fun n : ℕ => BoxRates.rate (pattern (s::v)) (n+1) (n+1) (n+1))
      atTop (𝓝 (value s v)) := by
  have ht := tendsto_add_atTop_nat 1
  exact (valid _).2 _ _ _ ht ht ht

theorem flip (v : List Bool) : value false v = value true (v.map Bool.not) :=
  tendsto_nhds_unique ((value_limit false v).congr'
    (Eventually.of_forall fun n => PeriodicRate.rate_false (n+1) (n+1) v n)) (value_limit _ _)

private theorem vanishes (k : ℝ) :
    Tendsto (fun n : ℕ => Real.log 2 / (((n:ℝ)+1)*k)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (Real.log 2/k)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [div_mul_div_comm,mul_one,mul_comm k]

theorem starts_positive (v : List Bool) : sIc ≤ value true v ∧ value true v ≤ sIh := by
  have hw := (value_limit true v).congr'
    (Eventually.of_forall fun n => PeriodicRate.rate_true (n+1) (n+1) v n)
  have hc := (cubic_limit v).sub (vanishes (true::v).length)
  have hh := hex_limit.add (vanishes (2 * ↑(true::v).length))
  rw [sub_zero] at hc
  rw [add_zero] at hh
  constructor
  · apply le_of_tendsto_of_tendsto hc hw
    exact Eventually.of_forall fun n => (WordSandwichFinite.sandwich _ _ _).1
  · apply le_of_tendsto_of_tendsto hw hh
    filter_upwards with n
    rw [← mul_assoc, mul_comm ((n:ℝ)+1) 2]
    exact (WordSandwichFinite.sandwich _ _ _).2

theorem extrema (s : Bool) (v : List Bool) : sIc ≤ value s v ∧ value s v ≤ sIh := by
  cases s
  · rw [flip]; exact starts_positive _
  · exact starts_positive _

theorem all_equal (h : sIc = sIh) (s : Bool) (v : List Bool) : value s v = sIc :=
  le_antisymm ((extrema s v).2.trans h.ge) (extrema s v).1

end
end IceEntropy.PeriodicExtrema
