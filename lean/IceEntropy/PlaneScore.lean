module

public import IceEntropy.PlaneStrictBoth

public section
namespace IceEntropy.PlaneClass
open Set AngularDomination MeasureTheory LogGeometry SlabIntegral PlaneGradient

variable {a b : ℝ} {L U V : P → ℝ} {Ω : Set P}

theorem strict_score (m : Material a b L)
    (st : ∀ p ∈ rect a b, ∀ q ∈ rect a b, p ≠ q →
      L ((p.1+q.1)/2,(p.2+q.2)/2) < (L p + L q)/2)
    (h : Lip a b U) (g : Lip a b V) (i : FiniteCost L Ω U) (j : FiniteCost L Ω V)
    (lo : FiniteCost L Ω (fun p => (U p+V p)/2) →
      (energy L Ω U + energy L Ω V)/2 ≤ energy L Ω (fun p => (U p+V p)/2)) :
    ∀ᵐ p ∂μ.restrict Ω, slope U p = slope V p := by
  let W := fun p => (U p + V p)/2
  let F := fun p => (cost L U p + cost L V p)/2
  unfold FiniteCost IntegrableOn at i j
  have iF : Integrable F (μ.restrict Ω) := (i.add j).div_const 2
  have hs := ae_restrict_of_ae (s := Ω) (slope_mid h g)
  have dichotomy : ∀ᵐ p ∂μ.restrict Ω,
      (slope U p = slope V p ∧ cost L W p = F p) ∨ cost L W p < F p := by
    filter_upwards [hs] with p hp
    simp only [cost, Function.comp_apply, F, W, hp]
    by_cases e : slope U p = slope V p
    · left
      refine ⟨e, ?_⟩
      rw [e,add_self_div_two,add_self_div_two,Prod.mk.eta,add_self_div_two]
    · exact Or.inr (st _ (h.mem m.x.le m.z.le p) _ (g.mem m.x.le m.z.le p) e)
  have le : cost L W ≤ᵐ[μ.restrict Ω] F :=
    dichotomy.mono fun _ e => e.elim (fun he => he.2.le) LT.lt.le
  have iw : Integrable (cost L W) (μ.restrict Ω) := by
    refine iF.mono' (measurable_cost m (h.mid g)).aestronglyMeasurable ?_
    filter_upwards [le] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative m (h.mid g) p)]
    exact hp
  have eq : cost L W =ᵐ[μ.restrict Ω] F := by
    apply (integral_eq_iff_of_ae_le iw iF le).mp
    refine le_antisymm (integral_mono_ae iw iF le) ?_
    unfold F
    rw [integral_div,integral_add i j]
    exact lo iw
  filter_upwards [dichotomy,eq] with p hp he
  exact (hp.resolve_right (not_lt_of_ge he.ge)).1

end IceEntropy.PlaneClass
