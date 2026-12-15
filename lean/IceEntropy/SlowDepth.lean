module

public import IceEntropy.SlowOptimal

/-! A bounded continuous detector of strict interior slopes and its integral along the step trace. -/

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

open StepProblem (trace)

def depth (x : ℝ) := max (1/4-|x-1/4|) 0

theorem depth_nonneg (x : ℝ) : 0 ≤ depth x := le_max_right _ _

theorem depth_le (x : ℝ) : depth x ≤ 1 :=
  max_le (by linarith only [abs_nonneg (x-1/4)]) zero_le_one

theorem depth_abs (x : ℝ) : ‖depth x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (depth_nonneg _)]
  exact depth_le _

theorem depth_cont : Continuous depth := by unfold depth; fun_prop

theorem depth_gap (x y : ℝ) : |depth x-depth y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left]
  simpa only [sub_sub_sub_cancel_right,abs_sub_comm y x] using
    abs_abs_sub_abs_le (y-1/4) (x-1/4)

theorem depth_pos {x : ℝ} (u : 0 < x) (v : x < 1/2) : 0 < depth x :=
  lt_max_of_lt_left (by rw [sub_pos,abs_lt]; constructor <;> linarith)

theorem depth_margin {x : ℝ} (p : 0 < a) (l : a ≤ depth x) : a ≤ x ∧ x ≤ 1/2-a := by
  have t := abs_le.mp (show |x-1/4| ≤ 1/4-a by
    have e := (le_max_iff.mp l).resolve_right p.not_ge
    linarith only [e])
  constructor <;> linarith only [t]

def Middle (U : P → ℝ) :=
  ∀ P : ℝ → Prop, (∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) (1/4)), P x) →
    ∃ x ∈ Set.Ioo (0:ℝ) (1/4), P x ∧ HasDerivAt (trace U) (deriv (trace U) x) x ∧
      0 < -deriv (trace U) x ∧ -deriv (trace U) x < 1/2

def interest (U : P → ℝ) : ℝ :=
  ∫ x in Set.Icc (0:ℝ) (1/4), depth (-deriv (trace U) x)

theorem Middle.pos (a : Middle U) : 0 < interest U := by
  let f := fun x => depth (-deriv (trace U) x)
  have i : IntegrableOn f (Set.Icc (0:ℝ) (1/4)) := by
    refine (integrableOn_const (C := (1:ℝ)) isCompact_Icc.measure_lt_top.ne).mono'
      (depth_cont.measurable.comp (measurable_deriv _).neg).aestronglyMeasurable ?_
    exact .of_forall fun _ => depth_abs _
  have n : 0 ≤ f := fun _ => depth_nonneg _
  apply lt_of_le_of_ne (integral_nonneg n)
  intro e
  have y := (integral_eq_zero_iff_of_nonneg n i).mp e.symm
  obtain ⟨x,_,h,_,l,r⟩ := a (fun x => f x = 0) y
  exact (depth_pos l r).ne' h

def secant (U : P → ℝ) (k : ℕ) (x : ℝ) :=
  (k:ℝ) * (trace U x-trace U (x+1/(k:ℝ)))

def reading (U : P → ℝ) (k : ℕ) : ℝ :=
  ∫ x in Set.Icc (0:ℝ) (1/4), depth (secant U k x)

theorem reading_limit (u : BoundedSlope U) :
    Tendsto (reading U) atTop (𝓝 (interest U)) := by
  have lip : LipschitzWith (1/2) (trace U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq,trace,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      using u.x x y 0
  have lim : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simp only [one_div]; exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact show 0 < 1/(n:ℝ) by positivity
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    have c : Continuous (trace U) := lip.continuous
    exact (depth_cont.comp (show Continuous (secant U n) by unfold secant; fun_prop)).aestronglyMeasurable
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · exact fun n => .of_forall fun _ => depth_abs _
  filter_upwards [ae_restrict_of_ae (lip.ae_differentiableAt (μ := volume))] with x hx
  apply depth_cont.continuousAt.tendsto.comp
  have w := (hx.hasDerivAt.tendsto_slope_zero_right.comp lim).neg
  simpa only [secant,Function.comp_def,one_div,inv_inv,smul_eq_mul,← mul_neg,neg_sub] using w

end
end IceEntropy.Slow
