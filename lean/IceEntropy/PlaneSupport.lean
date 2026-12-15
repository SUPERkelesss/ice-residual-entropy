module

public import IceEntropy.PlaneClass
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace IceEntropy.PlaneClass
open Set LogGeometry AngularDomination
noncomputable section

theorem scalar_support {f : ℝ → ℝ} {l r x : ℝ} (cv : ConvexOn ℝ (Icc l r) f)
    (h : x ∈ Ioo l r) : ∃ c : ℝ, ∀ y ∈ Icc l r, f x + c*(y-x) ≤ f y := by
  let S := (fun z => (f x - f z)/(x-z)) '' Ico l x
  have ne : S.Nonempty := ⟨_,l,⟨le_rfl,h.1⟩,rfl⟩
  have ub (y : ℝ) (hy : y ∈ Icc l r) (hxy : x < y) :
      (f y - f x)/(y-x) ∈ upperBounds S := by
    rintro _ ⟨z,hz,rfl⟩
    exact cv.slope_mono_adjacent ⟨hz.1,(hz.2.trans h.2).le⟩ hy hz.2 hxy
  have bd : BddAbove S := ⟨_,ub r ⟨(h.1.trans h.2).le,le_rfl⟩ h.2⟩
  refine ⟨sSup S, fun y hy => ?_⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have le : (f x - f y)/(x-y) ≤ sSup S := le_csSup bd ⟨y,⟨hy.1,hyx⟩,rfl⟩
    linear_combination (div_le_iff₀ (sub_pos.mpr hyx)).mp le
  · simp
  · linear_combination (le_div_iff₀ (sub_pos.mpr hxy)).mp (csSup_le ne (ub y hy hxy))

def anchor (F : P → ℝ) (B c : ℝ) (p : P) := F p - F (B,0) - c*(p.1-B)

theorem anchor_material {a b B : ℝ} {F : P → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : |B| < a) (cont : Continuous F) (cv : ConvexOn ℝ (rect a b) F)
    (even : ∀ p ∈ rect a b, F (p.1,-p.2) = F p)
    (strict : ∀ p ∈ rect a b, ∀ q ∈ rect a b, p.2 ≠ q.2 →
      F ((p.1+q.1)/2,(p.2+q.2)/2) < (F p + F q)/2) :
    ∃ c, Material a b (anchor F B c) := by
  have mem (x : ℝ) (hx : x ∈ Icc (-a) a) : (x,(0:ℝ)) ∈ rect a b :=
    ⟨abs_le.mpr hx,by simpa using hb.le⟩
  have line : ConvexOn ℝ (Icc (-a) a) (fun x => F (x,0)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
      cv.2 (mem x hx) (mem y hy) hu hv huv
  obtain ⟨c,hc⟩ := scalar_support line (show B ∈ Ioo (-a) a from abs_lt.mp hB)
  refine ⟨c, ha, hb, ?_, ⟨cv.1, ?_⟩, ?_, ?_⟩
  · unfold anchor
    fun_prop
  · intro p hp q hq u v hu hv huv
    have le := cv.2 hp hq hu hv huv
    simp only [anchor, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at le ⊢
    linear_combination le + (F (B,0) - c*B)*huv
  · intro p hp
    have hr : (p.1,-p.2) ∈ rect a b := ⟨hp.1, by simpa using hp.2⟩
    have le := cv.2 hp hr (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    have eq : (1/2:ℝ) • p + (1/2:ℝ) • (p.1,-p.2) = (p.1,0) := by
      ext <;> simp
      ring
    rw [eq, even p hp, smul_eq_mul] at le
    unfold anchor
    linear_combination le + hc p.1 (abs_le.mp hp.1)
  · intro p hp q hq hn
    simp only [anchor]
    linear_combination strict p hp q hq hn

end
end IceEntropy.PlaneClass
