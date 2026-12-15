module

public import IceEntropy.DiamondMinimum
public import IceEntropy.CommonReward
public import IceEntropy.StepResponse

/-! Planar tests for the diamond entropy and a conditional continuous
comparison. The unconditional proof in `StrictEntropy` uses discrete
localization and the observation defined below. -/

@[expose] public section
namespace IceEntropy.DiamondTests
open Filter Topology Set MeasureTheory LogGeometry SlabIntegral PlaneClass
open StepProblem DerivedDensities VariationalGap ForcedScores OneSidedResponse
open ThermodynamicLimit
open PairGraph (diamondCost diamond_bulk)
open DiamondBackground (m rho)
noncomputable section

/-- The tilted cylinder, with its nonlinear response integrated only at
the minimizing height of the prescribed trace. -/
def observation (R : ℝ → ℝ → ℝ) (B : ℝ) (U : P → ℝ) (t : ℝ) :=
  PlanarResponse.integral B R (VariationalGap.slope (height U)) (flux (height U)) t

/-- An unconditional test at a point of any full-measure set of slow
coordinates. The entropy used to obtain all three functions is fixed. -/
theorem two_tests :
    ∃ R F M, Data diamondCost R F M ∧
      ∃ c > 0, ∃ W, Optimal (normalized M) c W ∧
        ∀ V, Optimal (normalized M) c V → ∀ Q : ℝ → Prop,
          (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) (1/4)), Q x) →
          ∃ x ∈ Ioo (0:ℝ) (1/4), Q x ∧ ∃ B ∈ Ioo (0:ℝ) (1/2),
            HasDerivAt (trace V) (-B) x ∧
            ∃ ξ f U, Material (1/2) 1 (anchor F B ξ) ∧ AngularRays.Slopes f ∧
              Cylinder (1/2) 1 1 B f (anchor F B ξ) U ∧
              ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < observation R B U t := by
  obtain ⟨R,F,M,d⟩ := derive diamond_bulk
  exact ⟨R,F,M,d,StepProblem.two_tests diamond_bulk d⟩

/-- Data for the pulled-back negative optimizer in TR §4. The two
background values are computed from the same diamond cost. -/
structure Comparison (t z : ℝ) where
  mean : ℕ → ℝ
  g : ℕ → ℝ
  base : ℕ → ℝ
  I : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  error : ℕ → ℝ
  feasible : ∀ n, mean n ∈ SquareCost.J
  positive : ∀ n, 0 < g n
  small : Tendsto g atTop (𝓝 0)
  test : ∀ n, base n + g n*I n + t*m (mean n) (g n) ≤ A n
  near : ∀ n, B n ≤ base n - g n*I n + t*m (mean n) (-g n) + g n*error n
  negligible : Tendsto error atTop (𝓝 0)
  limit : Tendsto I atTop (𝓝 z)

def Comparison.trials {t z : ℝ} (q : Comparison t z) : Trials t z where
  g := q.g
  A := q.A
  B := q.B
  base := q.base
  I := q.I
  F := fun n => m (q.mean n) 0
  mP := fun n => m (q.mean n) (q.g n)
  mM := fun n => m (q.mean n) (-q.g n)
  r := fun n => rho (q.mean n) (q.g n)
  e := q.error
  positive := q.positive
  plus := fun n => DiamondBackground.gain (q.feasible n) _
  minus := fun n => DiamondBackground.m_le_zero_force (q.feasible n) _
  test := q.test
  near := q.near
  background := DiamondBackground.rho_limit q.feasible q.small
  error := q.negligible
  limit := q.limit

/-- The scalar problem at a prescribed trace, and the one-sided tests
at its linear optima. The observation on the trial space is continuous
and agrees with the cylinder integral only at the prescribed optimizer. -/
def Lifted (S : Surfaces) (t value : ℝ) : Prop :=
  ∃ (p : Problem) (I : p.X → ℝ), Continuous I ∧ I p.x₀ = value ∧
    ∀ n w x, p.Optimal n w x →
      ∃ q : Comparison t (I x), S.left = S.right → ∀ k, q.A k ≤ q.B k

/-- A sufficient form of TR §3.4 for the local problems. Equal traces
need only give equal pairings at the countably many grid potentials. -/
theorem Lifted.of_common {S : Surfaces} {t value : ℝ}
    (p : Problem) (I : p.X → ℝ) (ci : Continuous I) (id : I p.x₀ = value)
    (h : ∀ n w x, p.Optimal n w x →
      ∃ (q : Comparison t (I x)) (U V : ℕ → CommonReward.Family),
        (∀ k, q.A k = (U k).value 1 ∧ q.B k = (V k).value 1) ∧
        (S.left = S.right → ∀ k, CommonReward.Common (U k) (V k))) :
    Lifted S t value := by
  refine ⟨p,I,ci,id,?_⟩
  intro n w x opt
  obtain ⟨q,U,V,eq,matched⟩ := h n w x opt
  refine ⟨q,fun e k => ?_⟩
  rw [(eq k).1,(eq k).2,(matched e k).values]

/-- Localization at a good slow coordinate. An unbounded subsequence
of reciprocal depths is enough. -/
def AtMean (S : Surfaces) (R : ℝ → ℝ → ℝ) (F : P → ℝ) (B : ℝ) : Prop :=
  ∀ ξ f U, Material (1/2) 1 (anchor F B ξ) → AngularRays.Slopes f →
    Cylinder (1/2) 1 1 B f (anchor F B ξ) U →
    ∃ᶠ m in atTop, Lifted S (depth m) (observation R B U (depth m))

/-- A sufficient condition for the continuous route. Only one slow
optimizer needs to have the stated localization property. -/
def Localization (S : Surfaces) : Prop :=
  ∀ R F M, Data diamondCost R F M →
    ∀ c > 0, (∃ W, Optimal (normalized M) c W) →
      ∃ V, Optimal (normalized M) c V ∧
        ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) (1/4)),
          ∀ B ∈ Ioo (0:ℝ) (1/2), HasDerivAt (trace V) (-B) x → AtMean S R F B

theorem strict_of_localization (S : Surfaces) (h : Localization S) : sIc < sIh := by
  obtain ⟨R,F,M,d,c,hc,W,w,tests⟩ := two_tests
  obtain ⟨V,v,good⟩ := h R F M d c hc ⟨W,w⟩
  obtain ⟨_,_,loc,B,hB,dx,ξ,f,U,mat,slopes,cyl,pos⟩ := tests V v _ good
  have lim : Tendsto depth atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun m => show 0 < 1 / ((m:ℝ) + 1) by positivity⟩
  obtain ⟨m,⟨p,I,ci,identify,trials⟩,hp⟩ :=
    ((loc B hB dx ξ f U mat slopes cyl).and_eventually (lim.eventually pos)).exists
  have ht : 0 ≤ depth m := by unfold depth; positivity
  apply lt_of_not_ge
  intro he
  refine p.force I ci ht (by rw [identify]; exact hp) ?_ (common S he)
  intro n w x hx
  obtain ⟨q,hq⟩ := trials n w x hx
  exact ⟨q.trials,hq⟩

end
end IceEntropy.DiamondTests
