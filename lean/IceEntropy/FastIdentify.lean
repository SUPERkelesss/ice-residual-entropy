module

public import IceEntropy.FastLower
public import IceEntropy.PlaneShift

/-! A limiting height with the prescribed trace up to a constant, and no more than the optimal energy, agrees with the cylinder after normalization. -/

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

def Match (U W : P → ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, U (x,0)-U 0 = W (x,0)-W 0

theorem Match.all (e : Match U W) (u : Period 1 B U) (w : Period 1 B W) (x : ℝ) :
    U (x,0)-U 0 = W (x,0)-W 0 := by
  have f : Function.Periodic (fun y => U (y,0)-W (y,0)) 1 := by
    intro y
    simp only [u y 0,w y 0,add_sub_add_right_eq_sub]
  have l := (f.int_mul ⌊x⌋).sub_eq x
  rw [mul_one] at l
  have z := e (x-⌊x⌋) ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one x]⟩
  linarith only [z,l]

def fit (U W : P → ℝ) := PlaneClass.shift 0 (W 0-U 0) (PlaneClass.flatten U)

theorem fit_cost (L U W : P → ℝ) {p : P} (hp : 0 < p.2) :
    PlaneClass.cost L (fit U W) p = PlaneClass.cost L U p := by
  rw [fit,PlaneClass.cost,Function.comp_apply,slope_shift,add_zero,Prod.mk.eta]
  exact cost_flatten L U hp

theorem fit_box (L U W : P → ℝ) (s : ℝ) :
    energy L (box s) (fit U W) = energy L (box s) U := by
  have e : μ.restrict (box s) = μ.restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) s) := by
    rw [ScalarGrid.box,μ,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := s))]
  unfold PlaneClass.energy
  rw [e]
  exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioc)
    fun _ hp => fit_cost _ _ _ hp.2.1

theorem identify {L : P → ℝ} {f : ℝ → ℝ}
    (m : Material (1/2) 1 L) (w : Cylinder (1/2) 1 1 B f L W)
    (u : Lip (1/2) 1 U) (p : Period 1 B U) (e : Match U W)
    (i : FiniteCost L (cell 1) U) (b : energy L (cell 1) U ≤ energy L (cell 1) W) :
    fit U W = W ∧ energy L (cell 1) W ≤ energy L (cell 1) U := by
  have a : Admits (1/2) 1 1 B f (fit U W) := by
    refine ⟨(u.flatten m.z.le).shift _ _,
      (show Period 1 B (PlaneClass.flatten U) from fun x z => p x _).shift _ _,?_⟩
    intro x z hz
    simp only [fit,PlaneClass.shift,PlaneClass.flatten,add_zero,max_eq_right hz,← w.adm.fixed x]
    linarith only [e.all p w.adm.per x]
  have c : Set.EqOn (PlaneClass.cost L (fit U W)) (PlaneClass.cost L U) (cell 1) :=
    fun _ h => fit_cost _ _ _ h.2
  have j : FiniteCost L (cell 1) (fit U W) :=
    IntegrableOn.congr_fun i c.symm (PlaneClass.cell_measurable _)
  have v : energy L (cell 1) (fit U W) = energy L (cell 1) U :=
    setIntegral_congr_fun (PlaneClass.cell_measurable _) c
  refine ⟨Cylinder.unique m one_pos ⟨a,j,?_⟩ w,(w.2.2 _ a j).trans_eq v⟩
  exact fun X h l => v.trans_le (b.trans (w.2.2 X h l))

end
end IceEntropy.Fast
