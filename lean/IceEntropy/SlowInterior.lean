module

public import IceEntropy.SlowWindows

/-! The positive step response forces a nonvanishing fraction of interior block values in the original stack. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
open PlaneClass (Lip Material Period FiniteCost cell energy)
open StepProblem (Optimal)
open ScalarGrid (ix ix_meas ix_mean pointwise)
open MeasureTheory
noncomputable section

variable {D L h j : ℕ → ℕ} [∀ n, NeZero (D n)] [∀ n, NeZero (L n)]
  {b : ∀ n, ZMod (L n) → ℝ} {δ : ℕ → ℝ} {Z : ℕ → P → ℝ}
  {R : ℝ → ℝ → ℝ} {F M U V W : P → ℝ} {a c ε : ℝ}

def partialMass {d : ℕ} [NeZero d] (v : ZMod d → ℝ) :=
  ∫ x in Set.Icc (0:ℝ) (1/4), depth (v (ix d x))

theorem partial_le {d : ℕ} [NeZero d] (v : ZMod d → ℝ) :
    partialMass v ≤ massInside v := by
  let f := fun j : ℕ => depth (v j)
  have i := (ScalarGrid.ix_integral d f d).1
  rw [ScalarGrid.coord_one] at i
  have sub : Set.Icc (0:ℝ) (1/4) ⊆ Set.Ico (0:ℝ) 1 :=
    fun _ hx => ⟨hx.1,hx.2.trans_lt (by norm_num)⟩
  unfold massInside
  rw [zavg d (fun i => depth (v i)),← ix_mean d f]
  exact setIntegral_mono_set i (.of_forall fun _ => depth_nonneg _) (.of_forall sub)

namespace Profiles
variable (s : Profiles L b Z δ U)
include s

theorem averaged {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n => partialMass (running (L n/k) 1 (b n))) atTop (𝓝 (reading U k)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    let f := fun i : ℕ => depth (running (L n/k) 1 (b n) i)
    exact ((measurable_of_countable f).comp (ix_meas _)).aestronglyMeasurable
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · exact fun n => .of_forall fun _ => depth_abs _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact depth_cont.continuousAt.tendsto.comp (s.value hk hx)

theorem interior (u : BoundedSlope U) (p : Middle U) :
    ∃ a > 0, ∀ᶠ n in atTop, a ≤ massInside (b n) := by
  have r := p.pos
  let t := interest U/100
  have ht : 0 < t := by unfold t; positivity
  have lim : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨k,⟨hk,l⟩,g⟩ := (((eventually_ge_atTop (2:ℕ)).and
    (lim.eventually (gt_mem_nhds (sq_pos_of_pos ht)))).and
    ((reading_limit u).eventually (lt_mem_nhds (half_lt_self r)))).exists
  have y : interest U/3 < reading U k := lt_trans (by linarith only [r]) g
  have kp : 0 < k := by omega
  refine ⟨interest U/10,by positivity,?_⟩
  filter_upwards [s.full k kp,s.small.eventually (gt_mem_nhds ht),
    (s.averaged hk).eventually (lt_mem_nhds y)] with n e h v
  have q := (s.regular n).smooth (width_pos e kp) (Nat.div_le_self _ _) ht h.le
    ((ratio e kp).trans_le l.le)
  have f := v.trans_le ((partial_le _).trans q)
  unfold t at f
  linarith only [f,r]

end Profiles

end
end IceEntropy.Slow
