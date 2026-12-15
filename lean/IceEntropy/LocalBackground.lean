module

public import IceEntropy.LocalExtract
public import IceEntropy.DiamondMinimum
import all IceEntropy.SquareCost

/-! The exact background for every sign. The shear contributes a linear term in the conserved vertical flux. -/

@[expose] public section
namespace IceEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

open DiamondBackground (m rho)
open PairGraph (diamondCost)

variable {s : Bool} {B g j q : ℝ}

theorem in_J (hb : |B| ≤ 1/2) : B ∈ SquareCost.J := abs_le.mp hb

theorem marks_feasible (a : marks s B j q ∈ domain) :
    SquareCost.Feasible (1/2 - orient s q) (1/2 + (orient s q-B+orient s j)/2)
      (1/2 + (orient s q-B-orient s j)/2) (1/2 + B) :=
  ⟨a.1 0,a.1 1,a.1 2,a.1 3,by ring⟩

def floorCost (s : Bool) (B g : ℝ) := m B (orient s g) - orient s g*B/3
def resting (s : Bool) (B g : ℝ) := orient s (DiamondBackground.select B (orient s g))

theorem floor_le (a : marks s B j q ∈ domain) (g : ℝ) :
    floorCost s B g ≤ cost s B j q - g*q := by
  have l := DiamondBackground.lower (in_J (marks_mem.mp a).1) (marks_feasible a) (orient s g)
  change _ ≤ cost s B j q - _ at l
  rw [show ((1/2 + (orient s q-B+orient s j)/2)+(1/2 + (orient s q-B-orient s j)/2)-
      2*(1/2 - orient s q))/3 = orient s q-B/3 by ring] at l
  unfold floorCost
  cases s <;> simp only [orient_true,orient_false] at l ⊢ <;> linarith only [l]

theorem resting_cost (s : Bool) (B g : ℝ) :
    cost s B 0 (resting s B g) - g*resting s B g = floorCost s B g := by
  have h : cost s B 0 (resting s B g) =
      SquareCost.D diamondCost B (DiamondBackground.select B (orient s g)) := by
    simp only [cost,charge,marks,resting,orient_twice,show orient s (0:ℝ) = 0 by
      cases s <;> simp,add_zero,sub_zero]
    rfl
  rw [h,floorCost,m,DiamondBackground.objective,resting]
  cases s <;> simp only [orient_true,orient_false] <;> ring

theorem resting_mem (hb : |B| ≤ 1/2) (s : Bool) (g : ℝ) :
    marks s B 0 (resting s B g) ∈ domain := by
  have e := abs_le.mpr (DiamondBackground.selected (in_J hb) (orient s g)).1
  apply marks_mem.mpr
  refine ⟨hb,by unfold resting; cases s <;> simpa using e,?_⟩
  rw [resting,orient_twice,abs_zero,add_zero]
  exact (abs_sub _ _).trans ((add_le_add e hb).trans_eq (by norm_num))

def flat (N : ℕ) (σ : ℕ → Bool) (B g : ℝ) : Flow (ZMod N) where
  b _ _ := B
  j := 0
  q k _ := resting (σ k) B g

theorem resting_margin {r : ℝ} (hb : |B| ≤ 1/2-r) (_ha : 0 ≤ r) (hr : r ≤ 1/4)
    (h : |rho B (orient s g)| < 1/20) (i : Fin 4) :
    |marks s B 0 (resting s B g) i - 1/2| ≤ 1/2-r := by
  have e := abs_le.mp hb
  have d := abs_lt.mp h
  unfold DiamondBackground.rho at d
  fin_cases i <;> simp only [marks,resting,orient_twice,show orient s (0:ℝ) = 0 by
    cases s <;> simp] <;> simp <;> rw [abs_le] <;> constructor <;> linarith

theorem flat_trial {r : ℝ} (hb : |B| ≤ 1/2-r) (ha : 0 ≤ r) (hr : r ≤ 1/4)
    (h : ∀ s, |rho B (orient s g)| < 1/20) (N : ℕ) (σ : ℕ → Bool) (t : ℕ) :
    Trial σ t B r (flat N σ B g) := by
  refine ⟨⟨?_,fun k _ _ => resting_mem (hb.trans (sub_le_self _ ha)) _ _,
    fun _ => hb.trans (sub_le_self _ ha)⟩,fun _ => rfl,
    ⟨fun _ => hb,fun k _ _ => resting_margin hb ha hr (h (σ k))⟩⟩
  intro k _ x
  simp [flat,diff]

end
end IceEntropy.Localize
