module

public import IceEntropy.StepProblem
public import IceEntropy.PlanePolar
public import IceEntropy.PlaneClip
public import IceEntropy.PlaneXFlip

public section
namespace IceEntropy.StepProblem
open Set LogGeometry PlaneClass
variable {a : ℝ} {U L : P → ℝ} (m : Medium L) (h : Solution L a U)
include m h

theorem Solution.bounds (ha : 0 ≤ a) (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4)) (z : ℝ) :
    0 ≤ U (x,z) ∧ U (x,z) ≤ a := by
  have lo : Pinned a (U ⊔ fun _ => 0) := by
    refine ⟨h.pin.lip.max (lip_const m.mat 0), ?_, ?_⟩
    · simp [h.pin.center,ha]
    · intro t
      simp [-one_div,(h.pin.sides t).1,(h.pin.sides t).2]
  have hi : Pinned a (U ⊓ fun _ => a) := by
    refine ⟨h.pin.lip.min (lip_const m.mat a), ?_, ?_⟩
    · simp [h.pin.center]
    · intro t
      simp [-one_div,(h.pin.sides t).1,(h.pin.sides t).2,ha]
  obtain ⟨i,e⟩ := clip_max m.mat m.zero h.pin.lip h.finite 0
  obtain ⟨j,g⟩ := clip_min m.mat m.zero h.pin.lip h.finite a
  exact ⟨(le_max_right _ _).trans_eq (h.competitor m lo i e x hx z).symm,
    (h.competitor m hi j g x hx z).trans_le (min_le_right _ _)⟩

theorem Solution.even_x (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4)) (z : ℝ) :
    U (-x,z) = U (x,z) := by
  have v : Pinned a (xflip 0 U) := by
    refine ⟨h.pin.lip.xflip 0, by simp [xflip,h.pin.center], ?_⟩
    intro t
    simpa [xflip,neg_div] using (h.pin.sides t).symm
  have i := finite_xflip m.mat h.pin.lip m.horizontal (1/4) univ
  have e := energy_xflip m.mat h.pin.lip m.horizontal (1/4) univ
  rw [← neg_div] at i e
  simpa [xflip] using (h.competitor m v (i.mpr h.finite) e.le x hx z).symm

theorem Solution.even_z (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4)) (z : ℝ) :
    U (x,-z) = U (x,z) := by
  have v : Pinned a (zflip 0 U) := by
    refine ⟨h.pin.lip.zflip 0, by simp [zflip,h.pin.center], ?_⟩
    exact fun t => h.pin.sides (0-t)
  have i := finite_zflip m.mat h.pin.lip m.even 0 interval univ
  have e := energy_zflip m.mat h.pin.lip m.even 0 interval univ
  simpa [zflip] using (h.competitor m v (i.mpr h.finite) e.le x hx z).symm

theorem Solution.antitone_z (ha : 0 ≤ a) (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4))
    (s z : ℝ) (hs : 0 ≤ s) (hz : s ≤ z) : U (x,z) ≤ U (x,s) := by
  let t := (s+z)/2
  have ht : s ≤ t := by unfold t; linarith
  have v : Pinned a (polar t U) := by
    refine ⟨h.pin.lip.polar t, ?_, ?_⟩
    · have g := (h.bounds m ha 0 (by constructor <;> norm_num) (2*t)).2
      simp only [polar,ite_eq_left (hs.trans ht),zflip,sub_zero,h.pin.center,max_eq_left g]
    · intro u
      simp [-one_div,polar,zflip,(h.pin.sides u).1,(h.pin.sides u).2,
        (h.pin.sides (2*t-u)).1,(h.pin.sides (2*t-u)).2]
  obtain ⟨i,e⟩ := polar_energy m.mat h.pin.lip m.even t interval h.finite
  have g := h.competitor m v i e.le x hx s
  simp only [polar,ite_eq_left ht,zflip,show 2*t-s = z by unfold t; ring] at g
  exact (le_max_right _ _).trans_eq g.symm

theorem Solution.upper (ha : 0 ≤ a) (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4))
    (z : ℝ) (hz : 0 ≤ z) : U (x,z) ≤ U (x,0) :=
  h.antitone_z m ha x hx 0 z le_rfl hz

end IceEntropy.StepProblem
