module

public import IceEntropy.FastTraceLimit

/-! Bounded penalized costs force exact equality of the limiting primitive traces, up to the additive height constant. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open PlaneClass (energy)
open PlaneClass (Admits cost_flatten slope_shift)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))} {Q : ∀ n, Penalty (ZMod (N n))}
  {R : ℝ → ℝ → ℝ} {F M U W : P → ℝ} {i : ℕ} [NeZero i]
  {B ξ C c ε : ℝ}
  {T : ℕ → P → ℝ} {D : ℕ → ℝ} {u v : ∀ n, ZMod (N n) → ℝ}

theorem base_cont (u : Lip (1/2) 1 U) : Continuous (base U) :=
  ((u.loc (by norm_num) zero_le_one).continuous.comp
    (continuous_id.prodMk continuous_const)).sub continuous_const

theorem match_of_integral (a : Lip (1/2) 1 U) (b : Lip (1/2) 1 W)
    (h : (∫ x in Set.Icc (0:ℝ) 1, (base U x-base W x)^2) ≤ 0) : Match U W := by
  have c := ((base_cont a).sub (base_cont b)).pow 2
  have g := c.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  have z := integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) g
  have e := z.mp (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
  have p := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one e c.continuousOn
    continuous_const.continuousOn
  intro x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (p hx))

theorem stiff {f : ℕ → ℝ} (b : ∀ n, 0 ≤ D n) (l : Tendsto D atTop atTop)
    (e : Tendsto f atTop (𝓝 ε)) (h : Upper (fun n => D n/8*f n) C) : ε ≤ 0 := by
  by_contra! p
  obtain ⟨n,⟨hn,fn⟩,q⟩ := (((h 1 one_pos).and
    (e.eventually (lt_mem_nhds (half_lt_self p)))).and
    (l.eventually (eventually_gt_atTop ((C+1)*16/ε)))).exists
  have r := (div_lt_iff₀ p).mp q
  linarith only [hn,r,mul_le_mul_of_nonneg_left fn.le (b n)]

theorem forced_match
    (l : Tendsto N atTop atTop) (a : Lip (1/2) 1 U) (b : Lip (1/2) 1 W)
    (av : ∀ n, Lip (1/2) 1 (V n)) (at' : ∀ n, Lip (1/2) 1 (T n))
    (v0 : ∀ p, Tendsto (fun n => V n p) atTop (𝓝 (U p)))
    (t0 : ∀ p, Tendsto (fun n => T n p) atTop (𝓝 (W p)))
    (pres : ∀ n, Presents (N n) (H n) (V n) (Z n))
    (d : ∀ n, 0 ≤ D n) (dl : Tendsto D atTop atTop)
    (cost : Upper (fun n => (force (N n) (T n) (d n)).cost ((Z n).b 0)) C) : Match U W := by
  have hu (n) : half ((Z n).b 0) := by
    rw [(pres n).1 _ (Nat.zero_le _)]
    exact fun _ => dx_bound (av n) _ _
  have hv (n) : half ((sample (N n) (T n)).b 0) := fun _ => dx_bound (at' n) _ _
  apply match_of_integral a b
  refine stiff d dl (distance_limit hu hv ?_ ?_) cost
  · exact fun _ => primitive_limit l av v0 (fun n _ hi => primitive_bottom (pres n) hi.le)
  exact fun _ => primitive_limit l at' t0 (fun n _ hi =>
    primitive_bottom (sample_presents _ 0 _) hi.le)

end
end IceEntropy.Fast
