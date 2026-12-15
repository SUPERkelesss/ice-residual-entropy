module

public import IceEntropy.SurfaceTests
public import IceEntropy.TentProfile
public import IceEntropy.PlanarResponse
public import IceEntropy.LipschitzHeight
public import IceEntropy.ForcedScores

/-!
A conditional assembly theorem for the strict inequality.

The hypotheses are mathematical obligations, not formal proofs of those
obligations. In particular these inputs still require the large-deviation
principle, the bulk entropy density and its facet formula, the construction
of the angular charts, comparison and localization of the continuum trials.
The two actual entropy constants and the finite-window implication have no
external hypotheses.
-/

@[expose] public section
namespace IceEntropy.VariationalGap
open Filter Topology MeasureTheory Set
open SurfaceTests ThermodynamicLimit CornerScaling CornerBarrier SawtoothOrder
open InsertedPlane ForcedScores OneSidedResponse PlanarResponse
noncomputable section

/-- Paired values of the macroscopic surface action. -/
structure Surfaces where
  ι : Type
  left : ι → ℝ
  right : ι → ℝ
  realize : ∀ i, Approximates (left i) (right i)

theorem common (V : Surfaces) (h : sIh ≤ sIc) : V.left = V.right :=
  funext fun i => SurfaceTests.equal h (V.realize i)

def slope (U : Height) (p : ℝ × ℝ) := deriv (fun x => U x p.2) p.1
def flux (U : Height) (p : ℝ × ℝ) := -deriv (U p.1) p.2
def depth (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

/-- PC §5 for the original sawtooth. -/
structure Tooth (B : ℝ) (H : Height) : Prop where
  bottom_eq : ∀ x, H x 0 = bottom B x
  horizontal : Horizontal H
  comparison : Comparison H
  down : ∀ x t, 0 ≤ t → H x 0 - t ≤ H x t
  mid : Midpoints H B
  angular : Charts (profile H)

/-- The actual imposed bottom, its height solution and the lifted scalar
problem. Only the values of slab integrals at the prescribed optimizer
are identified with an integral of the nonlinear optimal response. -/
structure Replacement (B τ : ℝ) (R : ℝ → ℝ → ℝ) (H : Height) where
  U : Height
  modif : Modified H U τ
  imposed : PlanarResponse.trace B τ U
  horizontal : ∀ x y z, x ≤ y → 0 ≤ U y z - U x z ∧ U y z - U x z ≤ (y-x)/2
  vertical : ∀ x z t, |U x z - U x t| ≤ |z-t|
  P : Problem
  I : ℕ → P.X → ℝ
  continuous : ∀ m, Continuous (I m)
  identify : ∀ m, I m P.x₀ = PlanarResponse.integral B R (slope U) (flux U) (depth m)

/-- Input of TR §§2–4. No comparison of scalar values is imposed unless
the surface actions agree. -/
def Localized (V : Surfaces) (R : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ H : Height, Tooth B H ∧
    ∀ τ : ℝ, 0 < τ → 4*τ < min B (1/2-B) →
    ∃ d : Replacement B τ R H,
      ∀ m n w x, d.P.Optimal n w x →
        ∃ q : Trials (depth m) (d.I m x), V.left = V.right → ∀ k, q.A k ≤ q.B k

theorem separates {V : Surfaces} {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ} {B : ℝ}
    (hc : Density C R) (hb : 0 < B) (hu : B < 1/2) (hl : Localized V R B) :
    V.left ≠ V.right := by
  obtain ⟨H,a,change⟩ := hl
  obtain ⟨τ,hτ,hsmall,sign⟩ := PlanarResponse.sign hc hb hu a.bottom_eq a.horizontal
    a.comparison a.down a.mid a.angular
  obtain ⟨d,trial⟩ := change τ hτ hsmall
  have ev := sign d.U _ _ d.modif d.imposed
    (LipschitzHeight.primitive d.U d.horizontal d.vertical) 0 (by positivity)
  have limit : Tendsto depth atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun m => show 0 < 1 / ((m:ℝ) + 1) by positivity⟩
  obtain ⟨m,hm⟩ := (limit.eventually ev).exists
  have hp : 0 < depth m := by unfold depth; positivity
  have obs : 0 < d.I m d.P.x₀ := by
    rw [d.identify m]
    have hz := (lt_div_iff₀ hp).mp hm
    rw [zero_mul] at hz
    unfold slope flux
    exact hz
  exact d.P.force (d.I m) (d.continuous m) hp.le obs (trial m)

/-- Conditional strict inequality. The one-dimensional slow profile
is taken on the reflected quarter-period, so the selected mean is -f'. -/
theorem strict_of_variational_data {V : Surfaces} {C : SquareCost.Cost}
    {R : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hc : Density C R)
    (hf : ConvexOn ℝ (Icc 0 (1/4)) f)
    (hm : AntitoneOn f (Icc 0 (1/4)))
    (hl : LipschitzOnWith (1/2) f (Icc 0 (1/4)))
    (h₀ : f 0 = a) (he : f (1/4) = 0) (chart : TentProfile.TentChart f a)
    (good : ∀ᵐ y ∂volume.restrict (Icc (0:ℝ) (1/4)),
      0 < -deriv f y → -deriv f y < 1/2 → Localized V R (-deriv f y)) :
    sIc < sIh := by
  obtain ⟨_,_,hg,_,hb,hu⟩ := TentProfile.exists_slope hf hm hl h₀ he chart good
  exact lt_of_not_ge fun h => separates hc hb hu (hg hb hu) (common V h)

end
end IceEntropy.VariationalGap
