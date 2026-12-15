module

public import IceEntropy.SlowResolution

/-! The height, sign block length and resolution can be chosen so all comparisons hold on one mesh. -/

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
open Localize ThermodynamicLimit
noncomputable section

variable {L H h d p A N n : ℕ} [NeZero L] [NeZero A] [NeZero N]
  {R : ℝ → ℝ → ℝ} {F M W U : P → ℝ}
  {c g δ κ ι r K γ ζ η α C : ℝ}

structure Grid (s : Settings n δ) (L h d N : ℕ) [NeZero L] [NeZero N] (c C : ℝ)
    (M W : P → ℝ) : Prop where
  fine : n ≤ N
  tall : s.H ≤ h
  batch : Batch n d N
  trace : Rules N (X L N) (Y L N) (h*L*N) d (traceCap L c s.g s.ζ) s.η
  patch : Rules N (X L N) (Y L N) (h*L*N) d C s.η
  cover : CanSeal L (h*L) N (size L c s.g) s.η
  fast : Fast.CanSeal N s.H s.g n (s.g^2)
  swap : Lag.CanSwitch (L*N) (h*L*N) (width d) δ
  trial : price (L*N) (h*L*N) (normalized M) W ≤ energy (normalized M) (cell 1) W + δ

theorem select_grid (he : sIh ≤ sIc) (s : Settings n δ) (L : ℕ) [NeZero L]
    (hc : 0 ≤ C) (q : Data diamondCost R F M) (w : Optimal (normalized M) c W) :
    ∃ h d N : ℕ, ∃ _ : NeZero N, Grid s L h d N c C M W := by
  have l : Tendsto (fun h : ℕ => h*L) atTop atTop :=
    tendsto_atTop_mono (fun h => Nat.le_mul_of_pos_right h (NeZero.pos L)) tendsto_id
  have v : 0 ≤ traceCap L c s.g s.ζ := by
    have := size_nonneg L c s.g
    have := s.z
    unfold traceCap
    positivity
  obtain ⟨h,⟨hh,u⟩,a,b⟩ := (((eventually_ge_atTop s.H).and
    (l.eventually (free_to_sealed L (size_nonneg L c s.g) s.y))).and
      ((l.eventually (rules he L v s.y)).and (l.eventually (rules he L hc s.y)))).exists
  obtain ⟨d,r,t⟩ := (a.and b).exists
  obtain ⟨J,j,f⟩ := resolutions n d
  have nz : ∀ i, NeZero (J i) := fun i => ⟨(f i).1.pos.ne'⟩
  have big : Tendsto (fun i => L*J i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (NeZero.pos L)) j
  have m := (StepProblem.medium diamond_bulk q).mat
  have p := ScalarGrid.price_limit (t := fun i => h*(L*J i))
    m.x.le m.z.le m.cont w.lip big (.of_forall fun i => ScalarGrid.coord_multiple (L*J i) h)
  have y := ScalarGrid.box_le m w.lip w.finite h
  have z := big.eventually (Lag.switching h (width d) s.pos)
  have e := (Upper.of_limit p).enlarge y _ s.pos
  obtain ⟨i,⟨⟨hi,cap⟩,g,x,b'⟩,sw,tr⟩ :=
    ((j.eventually (((eventually_ge_atTop n).and s.cap).and (u.and (r.and t)))).and
      (z.and e)).exists
  obtain ⟨o,dv,batch⟩ := f i
  refine ⟨h,d,J i,inferInstance,hi,hh,batch,x o dv,b' o dv,g,cap,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact sw
  rw [Nat.mul_assoc]
  exact tr

end
end IceEntropy.Slow
