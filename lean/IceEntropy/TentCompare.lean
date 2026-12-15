module

public import IceEntropy.PlaneStripActions
public import IceEntropy.TentOrder
import Mathlib.Tactic.Linarith

public section
namespace IceEntropy.PlaneClass
open Set LogGeometry

theorem tent_compare {a : ℝ} {L U : P → ℝ} (ha : 0 < a) (hb : a < 1/8)
    (m : Material (1/2) (1/2) L)
    (h : Dirichlet (1/2) (1/2) L (Ico (-1/4+2*a) (1/4+2*a) ×ˢ Ioi 0) U) :
    TentOrder.StripComparison a (fun x z => U (x,z)) := by
  intro i j hi hj hd bot sides
  have hp : (0 : ℝ) < i := by exact_mod_cast hi
  have hle : (i : ℝ) ≤ j := by exact_mod_cast Nat.le_of_dvd hj hd
  have restrict (s : ℝ) (hs : (i : ℝ) ≤ s) :
      Dirichlet (1/2) (1/2) L (Ico 0 (4*a*i) ×ˢ Ioi 0) (scale s U) := by
    have hpos := hp.trans_le hs
    apply (h.dilate (by linarith) hpos).sub (measurableSet_Ico.prod measurableSet_Ioi)
      (measurableSet_Ico.prod measurableSet_Ioi)
    refine prod_mono (Ico_subset_Ico ?_ ?_) Subset.rfl
    · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    · rw [mul_comm s]
      exact mul_le_mul (by linarith) hs hp.le (by linarith)
  exact Dirichlet.strip_compare m (by positivity) (restrict i le_rfl) (restrict j hle) bot sides

end IceEntropy.PlaneClass
