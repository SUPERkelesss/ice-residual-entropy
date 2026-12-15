module

public import IceEntropy.PlaneStrict
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Horizontal rigidity for a strictly convex cost on a full strip. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open Set AngularDomination MeasureTheory LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {a b : ℝ} {L U V : P → ℝ} {Ω : Set P} {A B : Set (P → ℝ)}

theorem least_horiz (m : Material a b L)
    (st : ∀ p ∈ rect a b, ∀ q ∈ rect a b, p ≠ q →
      L ((p.1+q.1)/2,(p.2+q.2)/2) < (L p + L q)/2)
    (hu : Least L Ω A U) (hv : Least L Ω A V)
    (h : Lip a b U) (g : Lip a b V) (hm : (fun p => (U p+V p)/2) ∈ A) :
    ∀ᵐ p ∂μ.restrict Ω, (slope U p).1 = (slope V p).1 := by
  let W := fun p => (U p + V p)/2
  let F := fun p => (cost L U p + cost L V p)/2
  have iu : Integrable (cost L U) (μ.restrict Ω) := hu.2.1
  have iv : Integrable (cost L V) (μ.restrict Ω) := hv.2.1
  have iF : Integrable F (μ.restrict Ω) := (iu.add iv).div_const 2
  have hs := ae_restrict_of_ae (s := Ω) (slope_mid h g)
  have le : cost L W ≤ᵐ[μ.restrict Ω] F := by
    filter_upwards [hs] with p hp
    have aux := m.convex.2 (h.mem m.x.le m.z.le p) (g.mem m.x.le m.z.le p)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have mid : slope W p = (1/2:ℝ) • slope U p + (1/2:ℝ) • slope V p := by
      unfold W
      rw [hp]
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul] <;> ring
    simp only [cost,Function.comp_apply,F,mid]
    simp only [smul_eq_mul] at aux
    linarith only [aux]
  have iw : Integrable (cost L W) (μ.restrict Ω) := by
    refine iF.mono' (measurable_cost m (h.mid g)).aestronglyMeasurable ?_
    filter_upwards [le] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative m (h.mid g) p)]
    exact hp
  have eq : cost L W =ᵐ[μ.restrict Ω] F := by
    apply (integral_eq_iff_of_ae_le iw iF le).mp
    refine le_antisymm (integral_mono_ae iw iF le) ?_
    unfold F
    rw [integral_div,integral_add iu iv]
    change (energy L Ω U + energy L Ω V)/2 ≤ energy L Ω W
    linarith only [hu.2.2 W hm iw,hv.2.2 W hm iw]
  filter_upwards [hs,eq] with p hp he
  by_contra hn
  have lt := st _ (h.mem m.x.le m.z.le p) _ (g.mem m.x.le m.z.le p)
    (fun e => hn (congrArg Prod.fst e))
  simp only [W,cost,Function.comp_apply,F,hp] at he
  exact lt.ne he

private theorem horiz_line (h : Lip a b U) (ha : 0 ≤ a) {l x : ℝ} (hl : l ≤ x) (z : ℝ) :
    (∫ s in Ico l x, (slope U (s,z)).1) = U (x,z) - U (l,z) := by
  have lip : LipschitzWith ⟨a,ha⟩ (fun s => U (s,z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    exact h.x s t z
  have ac : AbsolutelyContinuousOnInterval (fun s => U (s,z)) l x :=
    lip.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [← ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hl, integral_Ico_eq_integral_Ioc]
  rfl

theorem eq_on_full {l r : ℝ} (h : Lip a b U) (g : Lip a b V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (_hl : l < r) (side : ∀ z, U (l,z) = V (l,z))
    (hs : ∀ᵐ p ∂μ.restrict (Ico l r ×ˢ univ), (slope U p).1 = (slope V p).1) :
    ∀ x ∈ Icc l r, ∀ z, U (x,z) = V (x,z) := by
  intro x hx z
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hs
  have hf := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)
  have he : (fun y => U (x,y)) =ᵐ[volume] (fun y => V (x,y)) := by
    filter_upwards [hf] with y hy
    have hi : (∫ s in Ico l x, (slope U (s,y)).1) =
        ∫ s in Ico l x, (slope V (s,y)).1 :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ico_subset_Ico_right hx.2) hy)
    rw [horiz_line h ha hx.1, horiz_line g ha hx.1, side y] at hi
    exact sub_left_inj.mp hi
  exact congrFun (Measure.eq_of_ae_eq he
    ((h.loc ha hb).continuous.comp (continuous_const.prodMk continuous_id))
    ((g.loc ha hb).continuous.comp (continuous_const.prodMk continuous_id))) z

end
end IceEntropy.PlaneClass
