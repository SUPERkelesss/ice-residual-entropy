module

public import IceEntropy.FastWitness
public import IceEntropy.ScalarGridObserved
public import IceEntropy.ScalarGridUpper
import all IceEntropy.SquareCost

/-! Projecting a four-component tilt onto its scalar slopes. The cost is sharp, and equality fixes the transverse component. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {R : ℝ → ℝ → ℝ} {F M U : P → ℝ} {ξ b j y : ℝ}

def projection (a : Tilt) : P := (a 3-1/2,a 1-a 2)
def direction (a : Tilt) := (a 1+a 2-2*a 0)/3

theorem project_marks (b j y : ℝ) : projection (marks true b j y) = (b,j) := by
  ext <;> simp [projection,marks]
  ring

theorem direct_marks (b j y : ℝ) : direction (marks true b j y) = y-b/3 := by
  simp [direction,marks]
  ring

theorem feasible {a : Tilt} (h : a ∈ domain) :
    SquareCost.Feasible (a 0) (a 1) (a 2) (a 3) := by
  have e := h.2
  rw [Fin.sum_univ_four] at e
  exact ⟨h.1 _,h.1 _,h.1 _,h.1 _,e⟩

theorem projected {a : Tilt} (h : a ∈ domain) :
    projection a ∈ AngularDomination.rect (1/2) 1 :=
  let p := PlanarCost.project (feasible h)
  ⟨abs_le.mpr p.1,abs_le.mpr p.2⟩

theorem evaluation (a : Tilt) : diamondCost (a 0) (a 1) (a 2) (a 3) = charge a := by
  have e : (![a 0,a 1,a 2,a 3] : Tilt) = a := by funext i; fin_cases i <;> rfl
  rw [diamondCost,e]
  rfl

theorem charge_least (d : Data diamondCost R F M) {a : Tilt} (h : a ∈ domain) :
    F (projection a) ≤ charge a :=
  (PlanarCost.le_cost diamond_bulk.continuous d.response.optimal d.projection (feasible h)).trans_eq
    (evaluation a)

theorem at_least (d : Data diamondCost R F M) {a : Tilt} (h : a ∈ domain)
    (e : charge a ≤ F (projection a)) :
    ScalarGrid.observed R (projection a) = direction a := by
  rw [observed_eq (projected h)]
  apply d.response.optimal _ _ _ _ (feasible h)
  intro x y z v eq
  rw [evaluation]
  have l := PlanarCost.le_cost diamond_bulk.continuous d.response.optimal d.projection v
  rw [eq] at l
  exact e.trans l

theorem lift_optimal (d : Data diamondCost R F M)
    (p : (b,j) ∈ AngularDomination.rect (1/2) 1) :
    ∃ y : ℝ, marks true b j y ∈ domain ∧ cost true b j y = F (b,j) := by
  obtain ⟨x,u,v,h,l,t,_⟩ := ResponseLaw.attained diamond_bulk.continuous d.response.optimal
    (in_rectangle p)
  have e : marks true b j (1/2-x) = ![x,u,v,1/2+b] := by
    funext i
    fin_cases i <;> simp [marks] <;> linarith only [h.2.2.2.2,l]
  have f := d.projection _ _ _ _ h t
  rw [show 1/2+b-1/2=b by ring,l] at f
  refine ⟨1/2-x,by rw [e]; exact PairGraph.feasible_mem h,?_⟩
  rw [cost,e,f]
  rfl

end
end IceEntropy.Fast
