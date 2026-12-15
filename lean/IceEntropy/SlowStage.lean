module

public import IceEntropy.SlowDelivery

/-! One finite stage combines both scales on one reference optimizer. It tests all odd depths up to the stage index. -/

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

structure Stage (n L h H N : ℕ) [NeZero L] [NeZero N] (δ g c : ℝ)
    (b : ZMod L → ℝ) (Z M W : P → ℝ) : Prop where
  slow : n ≤ L
  full : Multiple n L
  tall : n ≤ h
  fast : n ≤ H
  fine : n ≤ N
  odd : ∀ i : ℕ, Odd i → i ≤ n → i ∣ N
  pos : 0 < g
  small : g ≤ δ
  lip : BoundedSlope Z
  per : Period 1 0 Z
  base : Z 0 = 0
  close : Follows b Z δ
  regular : Vary b δ
  score : price (L*N) (h*(L*N)) (normalized M) Z - Reward c Z ≤
    energy (normalized M) (cell 1) W - Reward c W + 20*(|c|+1)*δ
  test : Testing n H N δ g b

theorem stage (he : sIh ≤ sIc) (n : ℕ) (hd : 0 < δ) (d : δ ≤ 1/4)
    (q : Data diamondCost R F M) (w : Optimal (normalized M) c W) :
    ∃ L h H N : ℕ, ∃ _ : NeZero L, ∃ _ : NeZero N, ∃ g b Z, Stage n L h H N δ g c b Z M W := by
  obtain ⟨s⟩ := settings n hd d
  obtain ⟨A,nz,l,ev,dv,f,a⟩ := period_length s c
  obtain ⟨h,d,N,nn,e⟩ := select_grid he s (A^11) (abs_nonneg (capacity A c s.g s.α n)) q w
  obtain ⟨u,r⟩ := exists_reference (A^11) N (A^9) (h*A^11*N) d Fast.up c s.g s.ζ s.z.le
  have p := pow_pos (NeZero.pos A) 9
  have v := r.vary (z := s.z) e.trace p s.tiny s.radius.strict.le a.wash
  obtain ⟨Z,b,y,o,x,t⟩ := comparison ev p s.z hd s.tolerance e.trace r e.cover e.swap q w.lip w.per
  refine ⟨A^11,h,s.H,N,inferInstance,nn,s.g,profile (u.b 0),Z,l,f,s.tall.trans e.tall,s.tall,
    e.fine,e.batch.odd_div,s.force,s.le,b,y,o,x,v.mono s.radius.le,?_,
    e.testing a dv (le_abs_self _) r⟩
  rw [← Nat.mul_assoc h]
  linarith only [t,e.trial,s.error_le a.wash c]

end
end IceEntropy.Slow
