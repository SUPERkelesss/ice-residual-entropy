module

public import IceEntropy.SlowFreeTrial
public import IceEntropy.SlowMacroscopic

/-! The mixed scalar height is near optimal and its entire bottom primitive tracks the reference of the positive stack. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
noncomputable section

variable {L N l T d : ℕ} [NeZero L] [NeZero N] {σ τ : ℕ → Bool}
  {c g ζ δ η ε C : ℝ} {U V : Flow (Space L N)}
  {i h : ℕ} {R : ℝ → ℝ → ℝ} {F M W Z : LogGeometry.P → ℝ} {A : Flow (ZMod (L*N))}

def error (L l : ℕ) (c g δ ζ η : ℝ) :=
  2*δ + 2*|c| *δ + 2*dataError L l c g + (ζ+η)/L

def Follows (b : ZMod L → ℝ) (Z : P → ℝ) (δ : ℝ) :=
  ∀ i ≤ L, |Fast.primitive b i-(Z 0-Z (coord L i,0))| ≤ 3*δ

theorem follows_of (a : gap (profile (U.b 0)) (profile (V.b 0)) ≤ 2*δ)
    (p : ∀ i ≤ L*N, |Fast.primitive ((collapse V).b 0) i-(Z 0-Z (coord (L*N) i,0))| ≤ δ) :
    Follows (profile (U.b 0)) Z δ := by
  intro i hi
  have y := p (i*N) (Nat.mul_le_mul_right N hi)
  rw [ScalarGrid.scale_coord,← primitive_profile] at y
  exact (abs_sub_le _ (Fast.primitive (profile (V.b 0)) i) _).trans
    ((add_le_add ((primitive_close _).trans a) y).trans_eq (by ring))

theorem reward (hl : 0 < l) (ev : Even L) (a : ∀ x, |A.b 0 x| ≤ 1/2)
    (p : ∀ i ≤ L*N, |Fast.primitive (A.b 0) i-(W 0-W (coord (L*N) i,0))| ≤ δ)
    (c g : ℝ) :
    |gain A (signal L N l c g)/L-Reward c W| ≤ dataError L l c g+|c| *δ :=
  (abs_sub_le _ _ _).trans (add_le_add (gain_close hl a c g) (primitive_reward ev p c))

theorem comparison (e : Even L) (hl : 0 < l) (z : 0 < ζ) (hd : 0 < δ) (f : η ≤ ζ*δ^2)
    (a : Rules N (X L N) (Y L N) (h*N) d (traceCap L c g ζ) η)
    (u : reference L N l (h*N) d Fast.up c g ζ z.le U)
    (s : CanSeal L h N (size L c g) η)
    (sw : Lag.CanSwitch (L*N) (h*N) (width d) δ)
    (q : Data diamondCost R F M) (w : BoundedSlope W) (y : PlaneClass.Period 1 0 W) :
    ∃ Z, BoundedSlope Z ∧ PlaneClass.Period 1 0 Z ∧ Z 0 = 0 ∧
      Follows (profile (U.b 0)) Z δ ∧
      ScalarGrid.price (L*N) (h*N) (normalized M) Z - Reward c Z ≤
        ScalarGrid.price (L*N) (h*N) (normalized M) W - Reward c W + error L l c g δ ζ η := by
  obtain ⟨V,v⟩ := exists_reference L N l (h*N) d Lag.phases c g ζ z.le
  have near := close_trace z hl hd f a u v
  have r := collapse_sealed v.1
  obtain ⟨Z,b,t,o,p,k⟩ := sw.lower q r
  obtain ⟨A,i,j,m⟩ := sw.upper q w y
  have n := div_le_div_of_nonneg_right (free_trial hl s i v) (res_pos L).le
  rw [add_div,add_div,net_units,net_units] at n
  have cu := abs_le.mp (reward hl e r.base p c g)
  have cv := abs_le.mp (reward hl e i.base j c g)
  refine ⟨Z,b,t,o,follows_of near p,?_⟩
  unfold error
  rw [add_div]
  unfold Lag.alternating at k m
  linarith only [k,m,n,cu,cv]

end
end IceEntropy.Slow
