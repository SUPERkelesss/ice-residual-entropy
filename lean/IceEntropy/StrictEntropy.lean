module

public import IceEntropy.SlowSequence
public import IceEntropy.MolecularConstant

/-!
# Strict three-dimensional entropy comparison

The reverse inequality would supply finite comparisons at both scales.
The step response forces interior slow windows along a subsequence.
Their localized scalar optimizers violate the positive cylinder response.
-/

@[expose] public section
namespace IceEntropy
open Filter Topology ThermodynamicLimit
open DerivedDensities LogGeometry
open PairGraph (diamondCost diamond_bulk)
open StepProblem (Optimal normalized)
noncomputable section

namespace Slow

theorem impossible {R : ℝ → ℝ → ℝ} {F M W : P → ℝ} {c : ℝ}
    (he : sIh ≤ sIc) (q : Data diamondCost R F M) (w : Optimal (normalized M) c W)
    (step : ∀ V, Optimal (normalized M) c V → Middle V) : False := by
  let δ := fun n : ℕ => 1/((n:ℝ)+4)
  have pos (n) : 0 < δ n := by unfold δ; positivity
  have bd (n) : δ n ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have t : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)+4) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    exact h.const_div_atTop 1
  choose L h H N nl nn g b Z s using fun n => stage he n (pos n) (bd n) q w
  obtain ⟨j,hj,U,u,z⟩ := (refining s t).extract q w
  obtain ⟨a,ha,m⟩ := (locate s t hj z).interior u.lip (step U u)
  exact reject s t hj ha m

end Slow

/-- Ice Ih has strictly larger residual entropy per molecule than ice Ic
in the joint thermodynamic limit of the three-dimensional periodic boxes. -/
theorem ThermodynamicLimit.sIc_lt_sIh : sIc < sIh := by
  obtain ⟨R,F,M,q⟩ := derive diamond_bulk
  obtain ⟨c,_,W,w,step⟩ := StepProblem.step_response diamond_bulk q (a := 1/16) (by norm_num)
  exact lt_of_not_ge fun he => Slow.impossible he q w step

/-- The configuration constants inherit the same strict ordering. -/
theorem MolecularConstant.ic_lt_ih : Real.exp sIc < Real.exp sIh :=
  Real.exp_lt_exp.mpr sIc_lt_sIh

theorem MolecularConstant.unequal :
    ¬ HexCubicEntropyEquality (Real.exp sIh) (Real.exp sIc) :=
  MolecularConstant.strict sIc_lt_sIh

end
end IceEntropy
