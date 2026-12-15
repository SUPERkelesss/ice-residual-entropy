module

public import IceEntropy.StepProblem
public import IceEntropy.PlaneCapLocal
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

public section
namespace IceEntropy.StepProblem
open Set LogGeometry PlaneClass

theorem Solution.convex {a : ℝ} {L U : P → ℝ} (m : Medium L) (h : Solution L a U)
    (up : ∀ x ∈ Icc (-1/4:ℝ) (1/4), ∀ z, U (x,z) ≤ U (x,0)) :
    ConvexOn ℝ (Icc 0 (1/4)) (fun x => U (x,0)) := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc _ _)
  intro l x r lh rh lx xr
  have hl := lx.trans xr
  have ll : -1/4 ≤ l := le_trans (by norm_num) lh.1
  have rr := rh.2
  let k := (U (r,0)-U (l,0))/(r-l)
  let c := U (l,0)-l*k
  have diff : k*(r-l) = U (r,0)-U (l,0) := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have hk : |k| ≤ 1/2 := by
    unfold k
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hl).ne')]
    exact h.pin.lip.x r l 0
  have side (z : ℝ) : U (l,z) ≤ affine (k,0) c (l,z) ∧ U (r,z) ≤ affine (k,0) c (r,z) := by
    simp only [affine,c,mul_zero,sub_zero]
    constructor
    · linarith only [up l ⟨ll,lh.2⟩ z]
    · linarith only [up r ⟨ll.trans hl.le,rr⟩ z,diff]
  obtain ⟨V,v,i,e,bnd,outside⟩ := cap_local m.mat m.even h.pin.lip hl hk side ll rr h.finite
  have p : Pinned a V := by
    refine ⟨v,?_,fun z => ⟨?_,?_⟩⟩
    · exact (outside 0 (fun h => not_lt_of_ge lh.1 h.1) 0).trans h.pin.center
    · exact (outside _ (fun h => not_lt_of_ge ll h.1) z).trans (h.pin.sides z).1
    · exact (outside _ (fun h => not_lt_of_ge rr h.2) z).trans (h.pin.sides z).2
  have eq := h.competitor m p i e x ⟨ll.trans lx.le,xr.le.trans rr⟩ 0
  have bound := eq.trans_le (bnd x ⟨lx.le,xr.le⟩ 0)
  simp only [affine,c,mul_zero,sub_zero] at bound
  refine le_trans (b := k) ?_ ?_
  · apply (div_le_iff₀ (sub_pos.mpr lx)).mpr
    linarith only [bound]
  · apply (le_div_iff₀ (sub_pos.mpr xr)).mpr
    linarith only [bound,diff]

theorem antitone_of_convex {f : ℝ → ℝ} (h : ConvexOn ℝ (Icc 0 (1/4)) f)
    (hn : ∀ x ∈ Icc 0 (1/4), 0 ≤ f x) (he : f (1/4) = 0) :
    AntitoneOn f (Icc 0 (1/4)) := by
  intro x hx y hy le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  rcases hy.2.eq_or_lt with eq | lt'
  · rw [eq,he]
    exact hn x hx
  have hs := h.slope_mono_adjacent hx ⟨by norm_num,le_rfl⟩ lt lt'
  rw [he] at hs
  have hle := hs.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hn y hy)) (sub_nonneg.mpr lt'.le))
  simpa using (div_le_iff₀ (sub_pos.mpr lt)).mp hle

end IceEntropy.StepProblem
