module

public import IceEntropy.AngularRepresentation

/-!
The full angular rigidity argument from the two identities of the
first variation.  The functionals supplied here are only norm-bounded
on bounded tests. All the required density, integrability, primitive
and common-full-measure assertions are conclusions.
-/

@[expose] public section
namespace IceEntropy.FunctionalChart
open MeasureTheory Set AngularDomination IntervalDensity AngularPrimitive
open AngularSupport AngularRays AngularCompletion
noncomputable section

variable {u v a b D : ℝ} {L : Point → ℝ} {h p q : ℝ → ℝ}

theorem dense {S : Set ℝ} (huv : u < v) (full : ∀ᵐ x ∂volume, x ∈ Icc u v → x ∈ S) :
    Icc u v ⊆ closure S := by
  have d := Measure.dense_of_ae full
  rw [← closure_Ioo huv.ne]
  refine closure_minimal ?_ isClosed_closure
  intro s hs
  apply mem_closure_iff.mpr
  intro o ho hso
  obtain ⟨t,⟨hto,hti⟩,ht⟩ := mem_closure_iff.mp (d s)
    (o ∩ Ioo u v) (ho.inter isOpen_Ioo) ⟨hso,hs⟩
  exact ⟨t,hto,ht (Ioo_subset_Icc_self hti)⟩

theorem closed (a b : ℝ) : IsClosed (rect a b) :=
  (isClosed_le continuous_fst.abs continuous_const).inter
    (isClosed_le continuous_snd.abs continuous_const)

theorem mid (a b : ℝ) : Midpoints (rect a b) := by
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  constructor
  · change |(x.1+y.1)/2| ≤ a
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le x.1 y.1]
  · change |(x.2+y.2)/2| ≤ b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le x.2 y.2]

structure Variation (u v a b : ℝ) (L : Point → ℝ) (p q : ℝ → ℝ) where
  F : Functional
  G : Functional
  C : ℝ
  pos : 0 ≤ C
  support : AngularDomination.Supports F G L u v a b p q
  identity : ∀ f, Measurable f → BoundedOn u v f →
    (∫ x in Icc u v, f x) = 0 → F f = -G (primitive u f)
  bound : ∀ g, Measurable g → ∀ M : ℝ, 0 ≤ M →
    (∀ x ∈ Icc u v, |g x| ≤ M) → |G g| ≤ C * M

theorem angular (huv : u < v) (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (cost : Cost L a b D) (strict : Strict L (rect a b) u v)
    (ch : Continuous h) (inside : ∀ s ∈ Icc u v, |h s| < a*|s|+b)
    (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ rect a b)
    (line : ∀ s ∈ Icc u v, s*p s-q s = h s)
    (ph : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, h t-h s = ∫ x in s..t, p x)
    (var : Variation u v a b L p q) : Angular h u v := by
  obtain ⟨_,E,_,hE,_,hg⟩ := both huv ha hb var.pos hD cost ch inside mp mq
    base line var.support var.identity var.bound
  obtain ⟨k,g,pair⟩ := AngularRepresentation.pair huv hE var.identity hg
  let S := {s ∈ Icc u v | |g s| ≤ E ∧ Valid h k L (rect a b) (s,p s,g s)}
  have valid := PointwiseSupport.valid_ae cost mp mq base line var.support
    pair.continuous.measurable pair.measurable (pair.continuous.integrableOn_Icc)
    pair.integrable pair.first pair.second
  have full : ∀ᵐ s ∂volume, s ∈ Icc u v → s ∈ S := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc,pair.bounded,valid] with s hs hb' hv
    exact ⟨hs,hb',hv⟩
  apply AngularCompletion.angular (M := max a E) huv ch pair.continuous cost.continuous
    (closed a b) (mid a b) strict (fun s (hs : s ∈ S) => hs.1)
    (dense huv full) full (fun s => (p s,g s)) _
    (fun _ hs => hs.2.2)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mpr pair.integrable) ph pair.increments
  intro s hs
  have bp := abs_le.mp ((base s hs.1).1.trans (le_max_left a E))
  have bg := abs_le.mp (hs.2.1.trans (le_max_right a E))
  exact ⟨⟨bp.1,bg.1⟩,⟨bp.2,bg.2⟩⟩

end
end IceEntropy.FunctionalChart
