module

public import IceEntropy.ScalarGridExhaust
public import IceEntropy.DiamondTests
import all IceEntropy.SquareCost

/-! The response observable has a continuous extension. Its integral agrees with the translated sawtooth test over a full period. -/

@[expose] public section
namespace IceEntropy.ScalarGrid
open Finset Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral Set PlaneGradient
open scoped BigOperators
noncomputable section

variable {B s : ℝ} {U L : P → ℝ} {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ}

def observed (R : ℝ → ℝ → ℝ) (p : P) :=
  R (max (-(1/2)) (min (1/2) p.1)) (max (-1) (min 1 p.2))

theorem in_rectangle {p : P} (h : p ∈ AngularDomination.rect (1/2) 1) :
    p ∈ EndpointAverage.Rectangle := by
  exact ⟨abs_le.mp h.1,abs_le.mp h.2⟩

theorem observed_eq {p : P} (h : p ∈ AngularDomination.rect (1/2) 1) :
    observed R p = R p.1 p.2 := by
  rw [observed,min_eq_right (abs_le.mp h.1).2,max_eq_right (abs_le.mp h.1).1,
    min_eq_right (abs_le.mp h.2).2,max_eq_right (abs_le.mp h.2).1]

theorem observed_cont (r : PlanarResponse.Density C R) : Continuous (observed R) := by
  let g (p : P) := (max (-(1/2)) (min (1/2) p.1),max (-1) (min 1 p.2))
  have bound (p : P) : g p ∈ EndpointAverage.Rectangle :=
    in_rectangle (p := g p) ⟨abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩
  exact (ResponseLaw.continuous r.continuous r.optimal).comp_continuous
    (show Continuous g by unfold g; fun_prop) bound

theorem bounded_box {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : Continuous L) (u : Lip a b U) (l r s : ℝ) :
    FiniteCost L (Icc l r ×ˢ Icc 0 s) U := by
  obtain ⟨D,hD⟩ := (LogLocal.compact_rect a b).exists_bound_of_continuousOn c.continuousOn
  exact IntegrableOn.of_bound (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    (c.measurable.comp (measurable_slope (u.loc ha hb))).aestronglyMeasurable D
    (.of_forall fun p => hD _ (u.mem ha hb p))

theorem shift_box {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : Continuous L) (u : Lip a b U) (h : Period 1 B U) (l s : ℝ) :
    energy L (Icc l (l+1) ×ˢ Icc 0 s) U = energy L (box s) U := by
  have row (x : ℝ) :
      energy L (Icc x (x+1) ×ˢ Icc 0 s) U =
        ∫ z in Icc 0 s, ∫ y in x..x+1, cost L U (y,z) := by
    have i := bounded_box ha hb c u x (x+1) s
    unfold FiniteCost IntegrableOn μ at i
    unfold energy μ
    rw [← Measure.prod_restrict] at i ⊢
    rw [integral_prod_symm _ i]
    simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
      integral_Icc_eq_integral_Ioc]
  have e : μ.restrict (box s) = μ.restrict (Icc 0 ((0:ℝ)+1) ×ˢ Icc 0 s) := by
    rw [box,μ,zero_add,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set Ico_ae_eq_Icc,
      Measure.restrict_congr_set (Ico_ae_eq_Icc (b := s))]
  rw [show energy L (box s) U = energy L (Icc 0 ((0:ℝ)+1) ×ˢ Icc 0 s) U by
    unfold energy; rw [e],row,row]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  exact (show Function.Periodic (fun x => cost L U (x,z)) 1 from
    fun x => h.cost_add L x z).intervalIntegral_add_eq l 0

theorem observation_eq (r : PlanarResponse.Density C R) (u : Lip (1/2) 1 U)
    (h : Period 1 B U) (s : ℝ) :
    DiamondTests.observation R B U s = energy (observed R) (box s) U := by
  rw [← shift_box (by norm_num) zero_le_one (observed_cont r) u h (-2*B) s,
    show -2*B+1 = 1-2*B by ring]
  apply setIntegral_congr_fun RectangleAverage.measurable_box
  intro p _
  exact (observed_eq (R := R) (u.mem (by norm_num) zero_le_one p)).symm

end
end IceEntropy.ScalarGrid
