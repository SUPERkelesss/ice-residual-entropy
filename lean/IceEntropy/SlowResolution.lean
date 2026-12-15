module

public import IceEntropy.SlowSettings

/-! Simultaneous divisibility for the slow grid, the alternating stack and every requested odd reciprocal depth. -/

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

variable {L H h d p A N n : ℕ}
  {R : ℝ → ℝ → ℝ} {F M W U : P → ℝ}
  {c g δ κ ι r K γ ζ η α C : ℝ}

def Multiple (n L : ℕ) := ∀ i : ℕ, 0 < i → i ≤ n → i ∣ L
def Batch (n d N : ℕ) := ∀ i : ℕ, Odd i → i ≤ n → i*width d ∣ N

theorem Multiple.mul (v : Multiple n L) (N : ℕ) : Multiple n (L*N) :=
  fun i h t => (v i h t).trans (Nat.dvd_mul_right _ _)

theorem Batch.odd_div (b : Batch n d N) (i : ℕ) (o : Odd i) (h : i ≤ n) : i ∣ N :=
  (Nat.dvd_mul_right _ _).trans (b i o h)

theorem Batch.depth (b : Batch n d N) (i : ℕ) (o : Odd i) (h : i ≤ n) : width d ∣ N/i := by
  obtain ⟨l,e⟩ := b i o h
  rw [e,Nat.mul_assoc,Nat.mul_div_cancel_left _ o.pos]
  exact Nat.dvd_mul_right _ _

theorem period_length (s : Settings n δ) (c : ℝ) :
    ∃ A : ℕ, NeZero A ∧ n ≤ A^11 ∧ Even (A^11) ∧ s.p ∣ A^11 ∧ Multiple n (A^11) ∧
      Clearance A s.H s.p s.r s.K c s.g s.ι s.κ := by
  obtain ⟨m,e⟩ := (clearance s.plan s.radius c).exists_forall_of_atTop
  let a := 2*s.p*n.factorial
  let A := a*(n+m+1)
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (by decide) s.radius.pos) (Nat.factorial_pos _)
  have h : n+m+1 ≤ A := Nat.le_mul_of_pos_left _ ha
  have t : 0 < A := by omega
  have dv : a ∣ A^11 := (Nat.dvd_mul_right a _).trans (dvd_pow_self A (by decide))
  have w : 2*s.p ∣ A^11 := (Nat.dvd_mul_right (2*s.p) n.factorial).trans dv
  have f : n.factorial ∣ A^11 := (Nat.dvd_mul_left _ _).trans dv
  have l := Nat.le_of_dvd (pow_pos t 11) (dvd_pow_self A (by decide : 11 ≠ 0))
  exact ⟨A,⟨t.ne'⟩,by omega,even_iff_two_dvd.mpr ((Nat.dvd_mul_right _ _).trans w),
    (Nat.dvd_mul_left _ _).trans w,fun _ i j => (Nat.dvd_factorial i j).trans f,e _ (by omega)⟩

theorem odd_multiple (n : ℕ) : ∃ u : ℕ, Odd u ∧ ∀ i, Odd i → i ≤ n → i ∣ u := by
  induction n with
  | zero =>
    exact ⟨1,odd_one,fun i o h => False.elim (o.pos.not_ge h)⟩
  | succ n ih =>
    obtain ⟨u,h,f⟩ := ih
    by_cases b : Odd (n+1)
    · refine ⟨(n+1)*u,b.mul h,?_⟩
      intro i o t
      rcases t.eq_or_lt with rfl|l
      · exact Nat.dvd_mul_right _ _
      exact (f _ o (Nat.le_of_lt_succ l)).trans (Nat.dvd_mul_left _ _)
    refine ⟨u,h,?_⟩
    intro i o t
    rcases t.eq_or_lt with rfl|l
    · exact (b o).elim
    exact f _ o (Nat.le_of_lt_succ l)

theorem resolutions (n d : ℕ) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ j, Odd (N j) ∧ width d ∣ N j ∧ Batch n d (N j) := by
  obtain ⟨u,o,i⟩ := odd_multiple n
  have y := o.mul (show Odd (width d) from ⟨d,rfl⟩)
  refine ⟨fun j => u*width d*(2*j+1),tendsto_atTop_mono (fun j => ?_) tendsto_id,?_⟩
  · exact le_trans (show j ≤ 2*j+1 by omega) (Nat.le_mul_of_pos_left _ y.pos)
  intro j
  refine ⟨y.mul ⟨j,rfl⟩,(Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _),?_⟩
  intro k h l
  exact (mul_dvd_mul (i k h l) (dvd_refl (width d))).trans (Nat.dvd_mul_right _ _)

end
end IceEntropy.Slow
