module

public import IceEntropy.PlaneChord
public import IceEntropy.PlaneLattice
public import IceEntropy.PlaneAffine
import Mathlib.Tactic.Ring

public section
namespace IceEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral AngularDomination
noncomputable section

variable {a b l r k c : ℝ} {U L : P → ℝ}

private theorem cap_finite_iff (m : Material a b L) (h : Lip a b U) :
    FiniteCost L (Ico l r ×ˢ univ) U ↔
      Integrable (fun z => ∫ x in Ico l r, cost L U (x,z)) := by
  have hi := row_integrable m h l r
  unfold IntegrableOn at hi
  unfold FiniteCost IntegrableOn μ
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    integrable_prod_iff' (measurable_cost m h).aestronglyMeasurable,
    and_iff_right (Filter.Eventually.of_forall hi)]
  simp only [Real.norm_eq_abs, abs_of_nonneg (nonnegative m h _)]

private theorem cap_integral (i : FiniteCost L (Ico l r ×ˢ univ) U) :
    energy L (Ico l r ×ˢ univ) U = ∫ z, ∫ x in Ico l r, cost L U (x,z) := by
  unfold FiniteCost IntegrableOn μ at i
  unfold energy μ
  rw [← Measure.prod_restrict, Measure.restrict_univ] at i ⊢
  exact integral_prod_symm _ i

theorem cap_energy (m : Material a b L)
    (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
    (h : Lip a b U) (hl : l < r) (hk : |k| ≤ a)
    (side : ∀ z, U (l,z) ≤ affine (k,0) c (l,z) ∧ U (r,z) ≤ affine (k,0) c (r,z))
    (i : FiniteCost L (Ico l r ×ˢ univ) U) :
    FiniteCost L (Ico l r ×ˢ univ) (U ⊓ affine (k,0) c) ∧
      energy L (Ico l r ×ˢ univ) (U ⊓ affine (k,0) c) ≤
        energy L (Ico l r ×ˢ univ) U := by
  let A := affine (k,0) c
  have ha : Lip a b A := affine_lip (q := (k,0)) ⟨hk,by simpa using m.z.le⟩ c
  let R := fun (V : P → ℝ) z => ∫ x in Ico l r, cost L V (x,z)
  have le : ∀ᵐ z ∂volume, R (U ⊓ A) z ≤ R U z := by
    have hs : ∀ᵐ p ∂μ, cost L (U ⊓ A) (p.2,p.1) + cost L (U ⊔ A) (p.2,p.1) =
        cost L U (p.2,p.1) + cost L A (p.2,p.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (cost_lattice L h ha)
    filter_upwards [Measure.ae_ae_of_ae_prod hs] with z hz
    have eq : R (U ⊓ A) z + R (U ⊔ A) z = R U z + R A z := by
      unfold R
      rw [← integral_add (row_integrable m (h.min ha) l r z) (row_integrable m (h.max ha) l r z),
        ← integral_add (row_integrable m h l r z) (row_integrable m ha l r z)]
      exact integral_congr_ae (ae_restrict_of_ae hz)
    have bound : (r-l)*L (k,0) ≤ R (U ⊔ A) z := by
      apply chord_row m even (h.max ha) hl z k
      change max (U (r,z)) (affine (k,0) c (r,z)) -
        max (U (l,z)) (affine (k,0) c (l,z)) = _
      rw [max_eq_right (side z).1,max_eq_right (side z).2]
      simp only [affine]
      ring
    have base : R A z = (r-l)*L (k,0) := by
      simp only [R,A,cost,Function.comp_apply,slope_affine,setIntegral_const,smul_eq_mul,
        Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hl.le)]
    exact le_of_add_le_add_right (eq.le.trans (add_le_add_right (base.le.trans bound) _))
  have iu : Integrable (R U) := (cap_finite_iff m h).mp i
  have iv : Integrable (R (U ⊓ A)) := by
    apply iu.mono' (measurable_cost m (h.min ha)).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards [le] with z hz
    have hn : 0 ≤ R (U ⊓ A) z := integral_nonneg fun x => nonnegative m (h.min ha) (x,z)
    rwa [Real.norm_eq_abs,abs_of_nonneg hn]
  have f := (cap_finite_iff (l := l) (r := r) m (h.min ha)).mpr iv
  refine ⟨f,?_⟩
  rw [cap_integral f,cap_integral i]
  exact integral_mono_ae iv iu le

end
end IceEntropy.PlaneClass
