module

public import IceEntropy.DerivedDensities
public import IceEntropy.PlanarBlowup
public import IceEntropy.TentLimit
public import IceEntropy.TentOrder
public import IceEntropy.VariationalGap

/-!
Physical versions of both tests. The only local hypotheses are the
compact comparison in a neighborhood of the corner and order comparisons
on the original domains. Neither a chart nor a limiting solution is
supplied to these theorems.
-/

@[expose] public section
namespace IceEntropy.PhysicalCorners
open Set MeasureTheory LogGeometry CornerScaling CornerBarrier LimitCoordinates
open DerivedDensities ProfileCharts SawtoothOrder InsertedPlane
noncomputable section

structure Tent (a : ℝ) (M : P → ℝ) (H : Height) : Prop where
  bottom_eq : ∀ x, H x 0 = TentOrder.bottom a x
  bounds : Bounds (1/2) (1/2) H
  nonneg : ∀ x z, 0 ≤ z → 0 ≤ H x z
  upper : ∀ x z, 0 ≤ z → H x z ≤ H x 0
  comparison : TentOrder.StripComparison a H
  optimal : PhysicalPatch.Near (1/2) (1/2) M (LimitCoordinates.extend H)

structure Tooth (B : ℝ) (F : P → ℝ) (H : Height) : Prop where
  bottom_eq : ∀ x, H x 0 = bottom B x
  horizontal : Horizontal H
  vertical : LimitSlopes.Vertical H
  comparison : Comparison H
  mid : Midpoints H B
  optimal : PhysicalPatch.Near (1/2) 1 F (LimitCoordinates.extend H)

variable {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ} {F M : P → ℝ}
  {a B : ℝ} {H : Height}

theorem tent_chart (hc : Data C R F M) (ha : 0 < a) (h : Tent a M H) :
    ∃ f : ℝ → ℝ, (∀ s, max s 0 / 2 - 1/2 ≤ f s ∧ f s ≤ max s 0 / 2) ∧
      (∀ s, 0 ≤ f s) ∧ AngularRays.Angular f (-2) 2 := by
  have hd := TentOrder.decreasing ha h.bottom_eq h.nonneg h.upper h.comparison
  have hu := TentOrder.upper h.bottom_eq h.upper
  have lim := TentLimit.converges hd hu
  have ray := (h.bounds.limit lim).ray (by norm_num) (by norm_num)
  have hom := TentLimit.homogeneous hd hu ray
  have low (x z : ℝ) (hz : 0 ≤ z) : H x 0 - z/2 ≤ H x z := by
    have e := h.bounds.2 x z 0 hz le_rfl
    rw [sub_zero,abs_of_nonneg hz] at e
    linarith [(abs_le.mp e).1]
  have bd := TentLimit.bounds hd hu (TentOrder.local_bottom ha h.bottom_eq) low
  have pn := TentLimit.nonneg hd hu h.nonneg
  obtain ⟨D,hD,cost⟩ := hc.costM
  obtain ⟨hl,hf,opt⟩ := PlanarBlowup.solves (by norm_num) (by norm_num) cost h.bounds
    h.optimal (.inr hd) lim hom
  exact ⟨_,bd,pn,tent hD cost hc.strictM hl hf bd pn opt⟩

theorem no_tent (hc : Data C R F M) (ha : 0 < a) (h : Tent a M H) : False := by
  obtain ⟨_,bd,pn,chart⟩ := tent_chart hc ha h
  exact TentExclusion.exclude bd pn chart

theorem tooth (hc : Data C R F M) (hB : 0 < B) (hC : B < 1/2) (h : Tooth B F H) :
    VariationalGap.Tooth B H := by
  have hd := decreasing hB hC h.bottom_eq h.comparison
  have down := ProfileCharts.down h.vertical
  have hb := local_corner hB hC h.bottom_eq (fun x hx z hz =>
    ⟨down x z hz,local_upper hB hC h.bottom_eq h.horizontal h.mid x hx z hz⟩)
  have lim := convergence hd hb
  have hom := LimitSlopes.profile_formula hd hb h.horizontal h.vertical
  have bs : Bounds (1/2) 1 H := by
    constructor
    · intro x y z hz
      have hh := (ProfileBounds.lipschitz (h.horizontal z hz)).dist_le_mul x y
      simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hh
    · intro x z t hz ht
      rw [one_mul]
      exact h.vertical x z t hz ht
  obtain ⟨D,hD,cost⟩ := hc.costF
  have opt := (PlanarBlowup.solves (by norm_num) zero_lt_one cost bs h.optimal
    (.inl hd) lim hom).2.2
  exact ⟨h.bottom_eq,h.horizontal,h.comparison,down,h.mid,
    sawtooth hD cost hc.strictF hB hC h.bottom_eq h.horizontal h.comparison h.vertical h.mid opt⟩

theorem full_drop (hc : Data C R F M) (hB : 0 < B) (hC : B < 1/2) (h : Tooth B F H) :
    ∀ x z, 0 < z → limitHeight H x z = min (x/2) 0 - z := by
  have hd := decreasing hB hC h.bottom_eq h.comparison
  have detail := tooth hc hB hC h
  have hb := local_corner hB hC h.bottom_eq (fun x hx z hz =>
    ⟨detail.down x z hz,local_upper hB hC h.bottom_eq h.horizontal h.mid x hx z hz⟩)
  intro x z hz
  rw [LimitSlopes.profile_formula hd hb h.horizontal h.vertical x z hz,
    profile_eq hd hb h.horizontal detail.angular,mul_sub,mul_min_of_nonneg _ _ hz.le,
    mul_zero,← mul_div_assoc,mul_div_cancel₀ _ hz.ne',mul_one]

end
end IceEntropy.PhysicalCorners
