module

public import IceEntropy.StrictComparison
public import IceEntropy.ProfileBounds
public import IceEntropy.LimitSlopes
public import IceEntropy.TentProfile
public import IceEntropy.MixedSquare
public import IceEntropy.InsertedPlane

/-!
PC §§4–5. Both angular chart constructions use the same compact
four-plane test and the same first-variation theorem. The vertical
slope at the center of the tooth is restricted only in the final
one-dimensional optimization.
-/

@[expose] public section
namespace IceEntropy.ProfileCharts
open Set MeasureTheory AngularRays AngularDomination HomogeneousChart
open LogGeometry LogInner CornerBarrier CornerScaling LimitSlopes
open InsertedPlane SawtoothOrder
noncomputable section

def StrictInside (L : P → ℝ) : Prop :=
  ∀ x ∈ rect (1/2) 1, ∀ y ∈ rect (1/2) 1,
    x ≠ y → (x.2 ≠ y.2 ∨ |x.2| < 1) →
    L ((x.1+y.1)/2,(x.2+y.2)/2) < (L x+L y)/2

variable {h : ℝ → ℝ} {L : P → ℝ} {D u v B : ℝ} {H : Height}

theorem tent (hD : 0 ≤ D) (cost : Cost L (1/2) (1/2) D) (st : MixedSquare.Strict L)
    (hl : LipschitzWith (1/2) h) (hf : ∀ᵐ s : ℝ, |flux h s| ≤ 1/2)
    (bd : ∀ s, max s 0 / 2 - 1/2 ≤ h s ∧ h s ≤ max s 0 / 2)
    (hn : ∀ s, 0 ≤ h s) (opt : Solves (1/2) (1/2) L h) : Angular h (-2) 2 := by
  have ev : ∀ᵐ s : ℝ, |flux (-h) s| ≤ 1/2 := by
    simp only [StrictComparison.flux_neg,abs_neg]
    exact hf
  have ee (s : ℝ) : edge (-(1/2)) s = -(max s 0 / 2) := by
    unfold edge
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs,min_eq_left (by linarith)]
      ring
    · rw [max_eq_right hs,min_eq_right (by linarith)]
      ring
  refine angular (by norm_num) (by norm_num) (by norm_num) le_rfl hD cost
    (fun p hp q hq ne _ => st p hp q hq fun e => ne (congrArg Prod.fst e)) hl
    (fun s _ => AngularAnchor.tent (hn s) (bd s).2) (ae_restrict_of_ae hf) hf opt ?_
  apply StrictComparison.flip
  apply StrictComparison.reserve (t := -(1/2)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hl.neg ev (fun s => neg_nonpos.mpr (hn s))
  · intro s
    rw [ee,Pi.neg_apply]
    linarith [(bd s).1]
  · intro s _
    rw [ee,Pi.neg_apply]
    linarith [(bd s).2]

theorem edge_eq (s : ℝ) : edge (1/2) s = min (s/2) 0 := by
  unfold edge
  rw [show 1/2*s=s/2 by ring]

theorem ray (hD : 0 ≤ D) (cost : Cost L (1/2) 1 D) (st : StrictInside L)
    (hs : Slopes h) (hb : Bounds h) (hf : ∀ᵐ s : ℝ, |flux h s| ≤ 1)
    (opt : Solves (1/2) 1 L h) (huv : u < v) (hB : 0 < B) (hB' : B ≤ 1)
    (interior : 0 ∈ Icc u v → B < 1)
    (inside : ∀ s ∈ Icc u v, |h s| < 1/2*|s|+B)
    (he : ∀ᵐ s ∂volume.restrict (Icc u v), |flux h s| ≤ B)
    (gap : ∀ s ∈ Icc u v, min (s/2) 0 - 1 < h s) : Angular h u v := by
  have hl := ProfileBounds.lipschitz hs
  refine angular huv (by norm_num) hB hB' hD cost ?_ hl inside he hf opt ?_
  · intro p hp q hq ne alt
    refine st p (smaller hB' hp) q (smaller hB' hq) (fun e => ne (congrArg Prod.fst e)) ?_
    exact alt.imp_right fun he => hp.2.trans_lt (interior he)
  · apply StrictComparison.reserve (t := 1/2) huv (by norm_num) zero_lt_one
      (by norm_num) hl hf (fun s => (hb s).2.trans (min_le_right _ _))
    · intro s
      rw [edge_eq]
      linarith [(hb s).2]
    · simpa only [edge_eq] using gap

theorem charts (hD : 0 ≤ D) (cost : Cost L (1/2) 1 D) (st : StrictInside L)
    (hs : Slopes h) (hb : Bounds h) (hf : ∀ᵐ s : ℝ, |flux h s| ≤ 1)
    (opt : Solves (1/2) 1 L h) : Charts h := by
  have gap (s : ℝ) (hd : -h 0 < 1) : min (s/2) 0 - 1 < h s := by
    rcases le_total s 0 with h₁ | h₁
    · linarith [min_le_left (s/2) 0,(hs s 0 h₁).2]
    · linarith [min_le_right (s/2) 0,(hs 0 s h₁).1]
  have side (u v) (huv : u < v) (ho : 0 ∉ Icc u v)
      (hh : ∀ s ∈ Icc u v, min (s/2) 0 - 1 < h s) : Angular h u v :=
    ray hD cost st hs hb hf opt huv zero_lt_one le_rfl (fun e => (ho e).elim)
      (fun s hi => AngularAnchor.sawtooth (hh s hi) (hb s).2) (ae_restrict_of_ae hf) hh
  constructor
  · intro x z hx hxz hd
    apply side _ _ (neg_lt_neg hxz) (fun hi => by linarith [hi.2])
    intro s hi
    linarith [(hs s (-x) hi.2).2,min_le_left (s/2) 0]
  · intro x z hx hxz hd
    apply side _ _ hxz (fun hi => by linarith [hi.1])
    intro s hi
    linarith [(hs x s hi.1).1,min_le_right (s/2) 0]
  · intro hd
    obtain ⟨r,hr,b,hb',hl,hi⟩ := ProfileBounds.central hs hb hd
    refine ⟨r,hr,ray hD cost st hs hb hf opt (by linarith) hb' hl.le (fun _ => hl)
      (fun s h => (hi s h).2) ?_ (fun s _ => gap s hd)⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    exact (hi s hs').1

theorem down (hv : Vertical H) (x t : ℝ) (ht : 0 ≤ t) :
    H x 0 - t ≤ H x t := by
  have e := hv x t 0 ht le_rfl
  rw [sub_zero,abs_of_nonneg ht] at e
  linarith [(abs_le.mp e).1]

theorem sawtooth (hD : 0 ≤ D) (cost : Cost L (1/2) 1 D) (st : StrictInside L)
    (hB : 0 < B) (hC : B < 1/2)
    (ht : ∀ x, H x 0 = bottom B x) (hs : Horizontal H) (hc : Comparison H)
    (hv : Vertical H) (hm : Midpoints H B)
    (opt : Solves (1/2) 1 L (profile H)) : Charts (profile H) := by
  have hd := decreasing hB hC ht hc
  have hb := local_corner hB hC ht (fun x hx z hz =>
    ⟨down hv x z hz,local_upper hB hC ht hs hm x hx z hz⟩)
  have lim := convergence hd hb
  have horiz : Slopes (profile H) := horizontal lim hs 1 zero_le_one
  refine charts hD cost st horiz (fun s => limit_bounds lim hb s 1 zero_le_one) ?_ opt
  apply HomogeneousSlope.ae_bound (ProfileBounds.lipschitz horiz) (profile_formula hd hb hs hv)
  intro s z hz
  rw [one_mul]
  exact vertical lim hv _ _ _ hz.le zero_le_one

end
end IceEntropy.ProfileCharts
