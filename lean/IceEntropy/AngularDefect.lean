module

public import IceEntropy.AngularPenalty
public import IceEntropy.BoundedRestriction
public import IceEntropy.LinearPrimitive
public import IceEntropy.AngularTrace

/-!
One Hahn–Banach separation of a convex epigraph on a fixed interval.
The bound on the angular defects is the only variational input.
No representation theorem for the full dual of L∞ is used.
-/

@[expose] public section
namespace IceEntropy.AngularDefect
open Set MeasureTheory AngularPenalty AngularPrimitive BoundedRestriction LinearPrimitive
open AngularDomination FunctionalChart AngularCompletion AngularRays
noncomputable section

abbrev Defects (u v : ℝ) := ℝ × E u v

def map (u v : ℝ) : Change →ₗ[ℝ] Defects u v where
  toFun y := (prefixMap u v y.1 v, restr u v (y.2-prefixMap u v y.1))
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,Prod.mk_add_mk]
    rw [add_sub_add_comm,map_add]
  map_smul' a y := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Pi.smul_apply,
      ← smul_sub, RingHom.id_apply]
    rfl

variable {u v a b D : ℝ} {L : ℝ × ℝ → ℝ} {p q h : ℝ → ℝ}

theorem controls (huv : u < v) (base : ∀ s ∈ Icc u v, (p s,q s) ∈ rect a b)
    {y : Change} (hy : admissible u v a b p q y) :
    |∫ x in Icc u v, y.1 x| ≤ ‖map u v y‖ ∧
    ∀ s ∈ Icc u v, |y.2 s - primitive u y.1 s| ≤ ‖map u v y‖ := by
  obtain ⟨hd,hw⟩ := bounds base hy
  have hp := bounded hy.1 hd
  change _ ≤ max ‖prefixMap u v y.1 v‖ ‖restr u v (y.2-prefixMap u v y.1)‖ ∧ _
  constructor
  · apply le_trans _ (le_max_left _ _)
    rw [eq_on hy.1 hd ⟨huv.le,le_rfl⟩,Real.norm_eq_abs]
    exact le_rfl
  · have B : BoundedOn u v (y.2-prefixMap u v y.1) := by
      obtain ⟨M,hM⟩ := hw
      obtain ⟨N,hN⟩ := hp
      exact ⟨M+N,fun s hs => (abs_sub _ _).trans (add_le_add (hM s hs) (hN s hs))⟩
    intro s hs
    rw [← eq_on hy.1 hd hs]
    exact (BoundedRestriction.le_norm B hs).trans (le_max_right _ _)

theorem zero_mean {f : ℝ → ℝ} (mf : Measurable f) (bf : BoundedOn u v f)
    (huv : u < v) (hm : (∫ s in Icc u v, f s) = 0) :
    map u v (f,0) = -map u v (0,primitive u f) := by
  have hv : prefixMap u v f v = 0 := (eq_on mf bf ⟨huv.le,le_rfl⟩).trans hm
  have hb := bounded mf bf
  have hb' : BoundedOn u v (primitive u f) := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun s hs => by rw [← eq_on mf bf hs]; exact hM s hs⟩
  have eq : restr u v (prefixMap u v f) = restr u v (primitive u f) := by
    apply lp.ext
    funext i
    rw [restr_apply hb,restr_apply hb',eq_on mf bf i.property]
  apply Prod.ext
  · change prefixMap u v f v = -prefixMap u v 0 v
    simp [hv]
  · change restr u v (0-prefixMap u v f) = -restr u v (primitive u f-prefixMap u v 0)
    simp [eq]

theorem variation (huv : u < v) (cost : Cost L a b D)
    (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ rect a b)
    (estimate : Estimate u v a b L p q) :
    Nonempty (Variation u v a b L p q) := by
  obtain ⟨C,hC,h⟩ := estimate
  have lower : ∀ z ∈ graph (map u v) u v a b p q L, -C * ‖z.1‖ ≤ z.2 := by
    rintro z ⟨y,hy,eq,he⟩
    obtain ⟨hm,hw⟩ := controls huv base hy
    rw [eq]
    exact (h y hy _ (norm_nonneg _) hm hw).trans he
  obtain ⟨T,ht,hb⟩ := CostSeparation.separate
    (convex_graph (map u v) cost mp mq base) hC lower
  let P := T.toLinearMap.comp (map u v)
  let F := P.comp (LinearMap.inl ℝ (ℝ → ℝ) (ℝ → ℝ))
  let G := P.comp (LinearMap.inr ℝ (ℝ → ℝ) (ℝ → ℝ))
  refine ⟨F,G,C,hC,?_,?_,?_⟩
  · intro d w md mw ok
    have at_trial : T (map u v (d,w)) ≤ energy u v L p q (d,w) :=
      ht (_,_) ⟨(d,w),⟨md,mw,ok⟩,rfl,le_rfl⟩
    change P (d,0) + P (0,w) ≤ _
    rw [← map_add,show ((d,0)+(0,w) : Change) = (d,w) by simp]
    exact at_trial
  · intro f mf bf hm
    change T (map u v (f,0)) = -T (map u v (0,primitive u f))
    rw [zero_mean mf bf huv hm,map_neg]
  · intro g _ M hM hg
    change |T (map u v (0,g))| ≤ _
    apply (hb _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    change max ‖prefixMap u v 0 v‖ ‖restr u v (g-prefixMap u v 0)‖ ≤ M
    simpa using max_le (show (0:ℝ) ≤ M from hM) (BoundedRestriction.norm_le hM hg)

/-- Version with representatives supplied. -/
theorem angular (huv : u < v) (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (cost : Cost L a b D) (strict : Strict L (rect a b) u v)
    (ch : Continuous h) (inside : ∀ s ∈ Icc u v, |h s| < a*|s|+b)
    (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ rect a b)
    (line : ∀ s ∈ Icc u v, s*p s-q s = h s)
    (ph : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, h t-h s = ∫ x in s..t, p x)
    (estimate : Estimate u v a b L p q) : Angular h u v := by
  obtain ⟨var⟩ := variation huv cost mp mq base estimate
  exact FunctionalChart.angular huv ha hb hD cost strict ch inside mp mq base line ph var

/-- A Lipschitz profile and the scalar estimate suffice.
Only the essential upper slope bound is required for the second component. -/
theorem of_profile (huv : u < v) (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (cost : Cost L a b D) (strict : Strict L (rect a b) u v)
    (hl : LipschitzWith ⟨a,ha.le⟩ h)
    (inside : ∀ s ∈ Icc u v, |h s| < a*|s|+b)
    (he : ∀ᵐ s ∂volume.restrict (Icc u v), |s*deriv h s - h s| ≤ b)
    (estimate : ∀ p q, Measurable p → Measurable q →
      (∀ s ∈ Icc u v, (p s,q s) ∈ rect a b) →
      (∀ s ∈ Icc u v, s*p s-q s = h s) →
      p =ᵐ[volume.restrict (Icc u v)] deriv h → Estimate u v a b L p q) :
    Angular h u v := by
  obtain ⟨p,q,mp,mq,base,ep,pr⟩ := AngularTrace.representatives ha hb hl he inside
  have bx : ∀ s ∈ Icc u v, (p s,q s) ∈ rect a b := fun s hs =>
    ⟨(base s hs).1,(base s hs).2.1⟩
  have line := fun s hs => (base s hs).2.2
  exact angular huv ha hb hD cost strict hl.continuous inside mp mq bx line pr
    (estimate p q mp mq bx line ep)

end
end IceEntropy.AngularDefect
