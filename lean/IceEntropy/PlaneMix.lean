module

public import IceEntropy.PlaneClass
import Mathlib.Tactic.Ring

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {a b t : ℝ} {L U V : P → ℝ} {Ω : Set P}

def blend (t : ℝ) (U V : P → ℝ) (p : P) := t*U p + (1-t)*V p

theorem Lip.blend (h : Lip a b U) (g : Lip a b V) (ht : t ∈ Icc (0:ℝ) 1) :
    Lip a b (blend t U V) := by
  have aux {x y z w c : ℝ} (hx : |x-y| ≤ c) (hz : |z-w| ≤ c) :
      |t*x+(1-t)*z-(t*y+(1-t)*w)| ≤ c := by
    rw [show t*x+(1-t)*z-(t*y+(1-t)*w) = t*(x-y)+(1-t)*(z-w) by ring]
    have ht' := sub_nonneg.mpr ht.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg ht']
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ht.1)
      (mul_le_mul_of_nonneg_left hz ht')).trans_eq (by ring)
  exact ⟨fun x y z => aux (h.x x y z) (g.x x y z), fun x y z => aux (h.z x y z) (g.z x y z)⟩

theorem slope_blend (h : Lip a b U) (g : Lip a b V) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂μ, slope (blend t U V) p = t • slope U p + (1-t) • slope V p := by
  have hx := h.x 1 0 0
  have hz := h.z 0 1 0
  simp only [sub_zero,abs_one,mul_one] at hx hz
  have ha := (abs_nonneg _).trans hx
  have hb := (abs_nonneg _).trans hz
  apply (grad_slope ((h.blend g ht).loc ha hb)).unique
    (e := fun p => t • slope U p + (1-t) • slope V p)
  filter_upwards [grad_slope (h.loc ha hb),grad_slope (g.loc ha hb)] with p hp gp
  refine ⟨(hp.1.const_mul t).add (gp.1.const_mul (1-t)), ?_⟩
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, neg_add, ← mul_neg]
  exact (hp.2.const_mul t).add (gp.2.const_mul (1-t))

theorem blend_energy (m : Material a b L) (h : Lip a b U) (g : Lip a b V)
    (ht : t ∈ Icc (0:ℝ) 1) (iu : FiniteCost L Ω U) (iv : FiniteCost L Ω V) :
    FiniteCost L Ω (blend t U V) ∧
      energy L Ω (blend t U V) ≤ t*energy L Ω U + (1-t)*energy L Ω V := by
  unfold FiniteCost IntegrableOn at iu iv ⊢
  have le : cost L (blend t U V) ≤ᵐ[μ.restrict Ω] blend t (cost L U) (cost L V) := by
    filter_upwards [ae_restrict_of_ae (s := Ω) (slope_blend h g ht)] with p hp
    change L (slope (blend t U V) p) ≤ _
    rw [hp]
    exact m.convex.2 (h.mem m.x.le m.z.le p) (g.mem m.x.le m.z.le p) ht.1
      (sub_nonneg.mpr ht.2) (by ring)
  have fi : Integrable (blend t (cost L U) (cost L V)) (μ.restrict Ω) :=
    (iu.const_mul t).add (iv.const_mul (1-t))
  have fw : Integrable (cost L (blend t U V)) (μ.restrict Ω) := by
    refine fi.mono' (measurable_cost m (h.blend g ht)).aestronglyMeasurable ?_
    filter_upwards [le] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative m (h.blend g ht) p)]
    exact hp
  refine ⟨fw,(integral_mono_ae fw fi le).trans_eq ?_⟩
  unfold blend energy
  rw [integral_add (iu.const_mul t) (iv.const_mul (1-t)), integral_const_mul, integral_const_mul]

end
end IceEntropy.PlaneClass
