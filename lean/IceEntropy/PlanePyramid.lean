module

public import IceEntropy.PlaneCylinder
import all IceEntropy.PlaneGradient

@[expose] public section
namespace IceEntropy.PlaneClass
open Set MeasureTheory LogGeometry SlabIntegral
noncomputable section

def pyramid (a : ℝ) (p : P) := max (a - |p.1|/2 - |p.2|/2) 0

theorem pyramid_lip (a : ℝ) : Lip (1/2) (1/2) (pyramid a) := by
  have aux (x y : ℝ) : |(|y|-|x|)/2| ≤ 1/2 * |x-y| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm x y]
    linarith [abs_abs_sub_abs_le_abs_sub y x]
  constructor
  · intro x y z
    unfold pyramid
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    dsimp only
    rw [show a - |x|/2 - |z|/2 - (a - |y|/2 - |z|/2) = (|y|-|x|)/2 by ring]
    exact aux x y
  · intro x z t
    unfold pyramid
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    dsimp only
    rw [show a - |x|/2 - |z|/2 - (a - |x|/2 - |t|/2) = (|t|-|z|)/2 by ring]
    exact aux z t

theorem pyramid_data {L : P → ℝ} {a : ℝ} (m : Material (1/2) (1/2) L)
    (zero : L (0,0) = 0) (h : a ∈ Icc 0 (1/8)) :
    Lip (1/2) (1/2) (pyramid a) ∧ pyramid a (0,0) = a ∧
      (∀ z, pyramid a (-1/4,z) = 0 ∧ pyramid a (1/4,z) = 0) ∧
      FiniteCost L (Ico (-1/4) (1/4) ×ˢ univ) (pyramid a) := by
  refine ⟨pyramid_lip a, by simp [pyramid,max_eq_left h.1], ?_, ?_⟩
  · intro z
    norm_num [pyramid]
    linarith [h.2,abs_nonneg z]
  · let D := {p : P | 1 < |p.2|}
    have hd : IsOpen D := isOpen_lt continuous_const continuous_snd.abs
    have cz (p : P) (hp : p ∈ D) : cost L (pyramid a) p = 0 := by
      have eq : pyramid a =ᶠ[nhds p] (fun _ => (0:ℝ)) := by
        filter_upwards [hd.mem_nhds hp] with q hq
        change 1 < |q.2| at hq
        exact max_eq_right (by linarith [abs_nonneg q.1, h.2] : a - |q.1|/2 - |q.2|/2 ≤ 0)
      rw [cost, Function.comp_apply, slope_eq_of_nhds eq]
      unfold PlaneGradient.slope
      simp [zero]
    have hi : FiniteCost L D (pyramid a) := by
      have hz : IntegrableOn (0 : P → ℝ) D μ := (integrable_zero _ _ _).integrableOn
      exact hz.congr_fun (fun p hp => (cz p hp).symm) hd.measurableSet
    have lo : FiniteCost L (Icc (-1/4) (1/4) ×ˢ Icc (-1) 1) (pyramid a) :=
      bounded_energy m (pyramid_lip a) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    apply IntegrableOn.mono_set (IntegrableOn.union lo hi)
    intro p hp
    rcases le_or_gt |p.2| 1 with hq|hq
    · exact .inl ⟨⟨hp.1.1,hp.1.2.le⟩,abs_le.mp hq⟩
    · exact .inr hq

end
end IceEntropy.PlaneClass
