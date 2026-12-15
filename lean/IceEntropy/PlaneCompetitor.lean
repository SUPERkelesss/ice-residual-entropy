module

public import IceEntropy.PlaneClass
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-energy competitor for a tilted periodic boundary. Lower the
boundary at speed b until it meets a parallel affine plane of zero cost. -/

public section
namespace IceEntropy.PlaneClass
open PlaneGradient LogGeometry MeasureTheory SlabIntegral Set Filter Topology

variable {a b w B : ℝ} {L : P → ℝ} {f : ℝ → ℝ}

private theorem max_diff {x y s t D : ℝ} (h : |x-y| ≤ D) (g : |s-t| ≤ D) :
    |max x s - max y t| ≤ D := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨g1,g2⟩ := abs_le.mp g
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, add_max]
    exact max_le_max (by linarith) (by linarith)
  · rw [sub_le_iff_le_add, add_max]
    exact max_le_max (by linarith) (by linarith)

theorem exists_competitor (m : Material a b L) (hw : 0 < w) (hB : |B| ≤ a)
    (hL : L (B,0) = 0) (hp : ∀ x, f (x+w) = f x + B*w)
    (hf : ∀ x y, |f x-f y| ≤ a*|x-y|) :
    ∃ U, Lip a b U ∧ Period w (B*w) U ∧ Fixed f U ∧ FiniteCost L (cell w) U := by
  let g := fun x => f x - B*x
  have pg : Function.Periodic g w := by intro x; unfold g; rw [hp]; ring
  have lf : LipschitzWith ⟨a,m.x.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact hf x y
  have cg : Continuous g := lf.continuous.sub (continuous_const.mul continuous_id)
  obtain ⟨M,hM⟩ := (pg.compact_of_continuous hw.ne' cg).exists_bound_of_continuousOn
    continuous_id.continuousOn
  have bound (x : ℝ) : |f x-B*x| ≤ M := by
    simpa [Real.norm_eq_abs,g] using hM (g x) (mem_range_self _)
  let T := 2*M / b
  let U : P → ℝ := fun p => max (B*p.1 - M) (f p.1 - b*p.2)
  have lip : Lip a b U := by
    constructor
    · intro x y z
      apply max_diff
      · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
      · rw [sub_sub_sub_cancel_right]
        exact hf x y
    · intro x z t
      apply max_diff
      · rw [sub_self,abs_zero]
        exact mul_nonneg m.z.le (abs_nonneg _)
      · rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos m.z, abs_sub_comm t z]
  have flat (x z : ℝ) (hz : T < z) : U (x,z) = B*x - M := by
    have h := (div_lt_iff₀ m.z).mp hz
    exact max_eq_left (by linarith [(abs_le.mp (bound x)).2] : f x - b*z ≤ B*x - M)
  have zero (p : P) (hp : T < p.2) : cost L U p = 0 := by
    have dx : HasDerivAt (fun x => U (x,p.2)) B p.1 := by
      simp_rw [fun x => flat x p.2 hp]
      simpa using ((hasDerivAt_id' p.1).const_mul B).sub_const M
    have dz : HasDerivAt (fun z => U (p.1,z)) 0 p.2 := by
      apply (hasDerivAt_const _ (B*p.1-M)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hp] with z hz using flat _ _ hz
    simp only [cost,Function.comp_apply,PlaneGradient.slope,dx.deriv,dz.deriv,neg_zero,hL]
  refine ⟨U,lip,?_,?_,?_⟩
  · intro x z
    simp only [U, hp, mul_add, max_add]
    congr 1 <;> ring
  · intro x
    simp only [U, mul_zero, sub_zero]
    exact max_eq_right (by linarith [(abs_le.mp (bound x)).1])
  · have lo : FiniteCost L (Icc 0 w ×ˢ Icc 0 T) U :=
      bounded_energy m lip (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hi : FiniteCost L (univ ×ˢ Ioi T) U := by
      have hzero : IntegrableOn (0 : P → ℝ) (univ ×ˢ Ioi T) μ :=
        (integrable_zero _ _ _).integrableOn
      apply hzero.congr_fun _ (MeasurableSet.univ.prod measurableSet_Ioi)
      exact fun p h => (zero p h.2).symm
    apply IntegrableOn.mono_set (IntegrableOn.union lo hi)
    intro p hp
    rcases le_or_gt p.2 T with h|h
    · exact .inl ⟨⟨hp.1.1,hp.1.2.le⟩,hp.2.le,h⟩
    · exact .inr ⟨mem_univ _,h⟩

end IceEntropy.PlaneClass
