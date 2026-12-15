module

public import IceEntropy.SlowGrid

/-! A good region on this grid supplies a single interior mean that works for every requested penalty and depth. -/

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
variable {s : Settings n δ} {u : Flow (Space (A^11) N)}
  {B a : ℝ}

structure Delivery (n H N : ℕ) [NeZero N] (δ g B : ℝ) : Prop where
  inside : Interior B g δ
  witness : ∀ i : ℕ, Odd i → i ≤ n → ∀ q : Penalty (ZMod N), Tame q n →
    ∃ Z, Fast.Witness q H (N/i) B g Z

def Testing (n H N : ℕ) [NeZero N] (δ g : ℝ) {L : ℕ} [NeZero L] (b : ZMod L → ℝ) :=
  ∀ a > 0, 7*δ < a/2 → a ≤ massInside b →
    ∃ B ∈ Set.Icc (a/2) (1/2-a/2), Delivery n H N δ g B

theorem Settings.inside (s : Settings n δ) (ha : 0 < a) (t : 7*δ < a/2)
    (b : B ∈ Set.Icc (a/2) (1/2-a/2)) : Interior B s.g δ := by
  have k : |B| ≤ 1/2-δ := by
    rw [abs_of_pos ((half_pos ha).trans_le b.1)]
    linarith only [b.2,t,s.pos]
  exact ⟨k,s.pos,s.small,s.rho B (k.trans (sub_le_self _ s.pos.le))⟩

theorem Grid.testing (e : Grid s (A^11) h d N c C M W)
    (a : Clearance A s.H s.p s.r s.K c s.g s.ι s.κ)
    (dv : s.p ∣ A^11) (p : capacity A c s.g s.α n ≤ C)
    (f : reference (A^11) N (A^9) (h*A^11*N) d Fast.up c s.g s.ζ s.z.le u) :
    Testing n s.H N δ s.g (profile (u.b 0)) := by
  intro x hx small mass
  have v := f.vary (z := s.z) e.trace (pow_pos (NeZero.pos A) _) s.tiny
    s.radius.strict.le a.wash
  obtain ⟨B,b,w,z,y,o,g⟩ := a.pick s.radius (u.b 0) dv (s.small.trans (by norm_num))
    hx small mass v
  have t := s.inside hx small b
  refine ⟨B,b,t,?_⟩
  intro i hi l q k
  have j := Nat.mul_le_mul_right N
    (e.tall.trans (Nat.le_mul_of_pos_right h (pow_pos (NeZero.pos A) 11)))
  exact Fast.localized s.plan z f e.patch p j t g y k (by rw [o]; exact s.payment)
    s.force e.fast s.slack s.tight (Nat.div_le_self _ _) s.high (e.batch.depth i hi l)

theorem Settings.tolerance (s : Settings n δ) : s.η ≤ s.ζ*δ^2 :=
  s.tiny.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.radius.strict.le s.radius.le _)
    s.z.le)

theorem Settings.error_le (s : Settings n δ) {l : ℕ} (k : (l:ℝ)/L ≤ s.κ^2) (c : ℝ) :
    error L l c s.g δ s.ζ s.η + δ ≤ 20*(|c|+1)*δ := by
  have o := s.small.trans (show (1:ℝ)/4 ≤ 1 by norm_num)
  have t := s.radius.square o
  have y : s.η ≤ δ := s.tiny.trans ((mul_le_of_le_one_right s.z.le (t.trans o)).trans s.bound)
  have r := div_le_self (add_nonneg s.z.le s.y.le)
    (show (1:ℝ) ≤ L by exact_mod_cast NeZero.pos L)
  have q := mul_le_mul (add_le_add le_rfl (s.le.trans o)) (k.trans t)
    (show 0 ≤ (l:ℝ)/L by positivity) (show 0 ≤ |c|+1 by positivity)
  unfold error dataError
  rw [abs_of_pos s.force]
  linarith only [s.pos,mul_nonneg (abs_nonneg c) s.pos.le,q,r,y,s.bound,s.le]

end
end IceEntropy.Slow
