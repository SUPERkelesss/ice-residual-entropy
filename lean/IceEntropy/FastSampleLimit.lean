module

public import IceEntropy.FastChange
public import IceEntropy.FastMatch

/-! Sampling at the moving mean recovers the energy of the limiting height on each fixed slab. -/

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

theorem stencil_change (N : ℕ) [NeZero N] (B b : ℝ) (U : P → ℝ) (x k : ℕ) :
    stencil N (change B b U) x k = transform B b (stencil N U x k) := by
  have t : (N:ℝ)*(ScalarGrid.coord N (x+1)-ScalarGrid.coord N x) = 1 := by
    rw [coord_step]
    field_simp [(res_pos N).ne']
  ext <;> simp only [stencil,change,transform,dx,dz,node]
  · linear_combination offset B b * t
  ring

theorem transform_limit {p : P} {f : ℕ → P} (l : Tendsto β atTop (𝓝 B))
    (e : Tendsto f atTop (𝓝 p)) :
    Tendsto (fun n => transform B (β n) (f n)) atTop (𝓝 p) := by
  have a := (ratio_limit l).const_sub 1
  simpa only [transform,sub_zero,one_mul,add_zero,Prod.mk.eta] using
    ((a.mul e.fst_nhds).add (offset_limit l)).prodMk_nhds (a.mul e.snd_nhds)

theorem sample_limit {L : P → ℝ} (c : Continuous L) (u : Lip (1/2) 1 U)
    (b : |B| < 1/2) (p : ∀ n, |β n| ≤ 1/2) (l : Tendsto β atTop (𝓝 B))
    (e : Tendsto N atTop atTop) (h : ℕ) :
    Tendsto (fun n => price (N n) (h*N n) L (change B (β n) U)) atTop
      (𝓝 (energy L (box h) U)) := by
  apply field_limit c (.of_forall fun n => coord_multiple (N n) h)
    (fun n i k => stencil_mem (change_lip b (p n) u) i k)
  filter_upwards [ae_restrict_mem (box_meas h),ae_restrict_of_ae
    (LogMin.ae_diff (u.loc (by norm_num) zero_le_one))] with x hx d
  have t := point_limit (V := fun _ => U) (l := fun _ => 1) e
    (.of_forall fun n => ⟨_,coord_multiple (N n) h⟩) (.of_forall fun n y _ => by
      rw [sub_self,abs_zero]; positivity) hx d
  simp only [avg,pair_one,mul_one] at t
  simpa only [block,stencil_change] using transform_limit l t

end
end IceEntropy.Fast
