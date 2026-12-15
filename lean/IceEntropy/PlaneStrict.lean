module

public import IceEntropy.PlaneLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality at the midpoint forces identical vertical slopes. Ordered
admissibility of min and max transfers minimality to the two new heights. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {a b : ℝ} {L U V : P → ℝ} {Ω : Set P} {A B : Set (P → ℝ)}

theorem least_vertical (m : Material a b L) (hu : Least L Ω A U) (hv : Least L Ω A V)
    (h : Lip a b U) (g : Lip a b V) (hm : (fun p => (U p+V p)/2) ∈ A) :
    ∀ᵐ p ∂μ.restrict Ω, (slope U p).2 = (slope V p).2 := by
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
  have lt := m.strict _ (h.mem m.x.le m.z.le p) _ (g.mem m.x.le m.z.le p) hn
  simp only [W,cost,Function.comp_apply,F,hp] at he
  exact lt.ne he

theorem least_lattice (m : Material a b L) (hu : Least L Ω A U) (hv : Least L Ω B V)
    (h : Lip a b U) (g : Lip a b V) (hmin : U ⊓ V ∈ A) (hmax : U ⊔ V ∈ B) :
    Least L Ω A (U ⊓ V) ∧ Least L Ω B (U ⊔ V) := by
  obtain ⟨imin,imax,sum⟩ := lattice m h g hu.2.1 hv.2.1
  have lo := hu.2.2 _ hmin imin
  have hi := hv.2.2 _ hmax imax
  refine ⟨⟨hmin,imin,?_⟩,⟨hmax,imax,?_⟩⟩
  · intro W hw iw
    linarith only [sum,hi,hu.2.2 W hw iw]
  · intro W hw iw
    linarith only [sum,lo,hv.2.2 W hw iw]

end
end IceEntropy.PlaneClass
