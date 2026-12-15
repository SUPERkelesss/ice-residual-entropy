module

public import IceEntropy.SlowComparison
public import IceEntropy.ScalarGridUpper
public import IceEntropy.StepResponse

/-! A near minimizer on expanding meshes has an optimal mixed half-cylinder limit. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
open PlaneClass (Lip Material Period FiniteCost cell energy)
open StepProblem (Optimal)
open ScalarGrid (ix ix_meas ix_mean pointwise)
open MeasureTheory
noncomputable section

variable {D L h j : ℕ → ℕ} [∀ n, NeZero (D n)] [∀ n, NeZero (L n)]
  {b : ∀ n, ZMod (L n) → ℝ} {δ : ℕ → ℝ} {Z : ℕ → P → ℝ}
  {R : ℝ → ℝ → ℝ} {F M U V W : P → ℝ} {a c ε : ℝ}

structure Path (D h : ℕ → ℕ) (Z : ℕ → P → ℝ) (M : P → ℝ) (c : ℝ) (W : P → ℝ) : Prop where
  tall : Tendsto h atTop atTop
  full : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop, k ∣ D n
  lip : ∀ n, BoundedSlope (Z n)
  per : ∀ n, Period 1 0 (Z n)
  base : ∀ n, Z n 0 = 0
  score : Upper (fun n => price (D n) (h n*D n) (normalized M) (Z n) - Reward c (Z n))
    (energy (normalized M) (cell 1) W - Reward c W)

theorem truncate {N s t : ℕ} [NeZero N] (m : Material (1/2) (1/2) F)
    (u : BoundedSlope U) (l : s ≤ t) : price N s F U ≤ price N t F U := by
  unfold ScalarGrid.price ScalarGrid.action ScalarGrid.total
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ =>
    expect_nonneg fun _ _ => m.nonneg _ (ScalarGrid.stencil_mem u _ _)

theorem Path.extract (s : Path D h Z M c W) (d : Data diamondCost R F M)
    (w : Optimal (normalized M) c W) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∃ U, Optimal (normalized M) c U ∧
      TendstoLocallyUniformly (Z ∘ j) U atTop := by
  have m := (StepProblem.medium diamond_bulk d).mat
  obtain ⟨j,hj,U,u,p,_,z⟩ := ScalarGrid.compact m.x.le m.z.le s.lip s.per s.base
    (β := fun _ => 0) tendsto_const_nhds
  have lim : Tendsto (fun n => Reward c (Z (j n))) atTop (𝓝 (Reward c U)) :=
    ((pointwise z (0,0)).sub (pointwise z (1/2,0))).const_mul c
  have div (k : ℕ) : ∀ᶠ n in atTop, k+1 ∣ D (j n) := hj.eventually (s.full _ (Nat.succ_pos k))
  have k : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have g := (s.score.comp hj).add (Upper.of_limit lim)
  have b (H : ℕ) : Upper (fun n => price (D (j n)) (H*D (j n)) (normalized M) (Z (j n)))
      (energy (normalized M) (cell 1) W - Reward c W + Reward c U) := by
    apply g.mono
    filter_upwards [(s.tall.comp hj).eventually (eventually_ge_atTop H)] with n hn
    rw [sub_add_cancel]
    exact truncate m (s.lip _) (Nat.mul_le_mul_right _ hn)
  obtain ⟨f,r⟩ := ScalarGrid.lower (N := fun n => D (j n)) m u (fun n => s.lip (j n)) z k div b
  refine ⟨j,hj,U,⟨⟨u,p,f⟩,?_⟩,z⟩
  intro V v
  exact (sub_le_iff_le_add.mpr r).trans (w.least V v)

end
end IceEntropy.Slow
