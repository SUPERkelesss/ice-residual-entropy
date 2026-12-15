module

public import IceEntropy.LagBuffer

/-! A small strict margin absorbs the correction when the running average is wider than the delayed block. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
noncomputable section

variable {N T k m s i : ℕ} [NeZero N] {σ τ : ℕ → Bool}
  {A : Split N} {V : Flow (ZMod N)} {r ε c : ℝ} {R : ℝ → ℝ → ℝ} {F M U : P → ℝ}

structure Ready (T : ℕ) (r c : ℝ) (A : Split N) : Prop extends Good T A where
  radius : 0 ≤ r
  step : 0 ≤ c
  slack : ∀ k ≤ T, ∀ p, |A.b k p| ≤ (1-r)/2
  vel : ∀ k < T, ∀ p, |diff 1 (A.v k) p| ≤ c
  drift : ∀ k < T, ∀ p, |A.b k p-A.b (k+1) p| ≤ c

namespace Ready
variable (a : Ready T r c A) (h : s*c ≤ r)
include a h

theorem near (z : k ≤ T) (p) : |(delay s A).b k p-A.b k p| ≤ r/2 := by
  simp only [delay,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right ((buffer_bound a.step
    (fun _ l => a.vel _ (l.trans_le z) p) s).trans h) (by norm_num)

theorem good : Good T (delay s A) := by
  refine ⟨by rw [delay_bottom]; exact a.mass,?_,a.left,?_,fun _ => delay_div a.toGood s⟩
  · intro k z p
    have b := (abs_sub_abs_le_abs_sub _ _).trans (a.near h z p)
    linarith only [b,a.slack k z p]
  intro k z p
  simp only [delay,lag]
  split
  · exact a.right _ (by omega) _
  norm_num

omit h in
theorem run (l : i ≤ k) (z : k ≤ T) (p) : |A.b k p-A.b i p| ≤ (k-i:ℕ)*c := by
  induction k, l using Nat.le_induction with
  | base => simp
  | succ k l ih =>
    have y := a.drift k z p
    rw [abs_sub_comm] at y
    refine (abs_sub_le _ (A.b k p) _).trans
      ((add_le_add y (ih (by omega))).trans_eq ?_)
    rw [show k+1-i=k-i+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

theorem prior (z : k < T) (l : s ≤ k) (p) :
    |(delay s A).b (k+1) p-A.b (k-s+1) p| ≤ 2*r := by
  have t := a.run (i := k-s+1) (k := k+1) (by omega) z p
  rw [show k+1-(k-s+1)=s by omega] at t
  exact (abs_sub_le _ (A.b (k+1) p) _).trans ((add_le_add (a.near h z p) (t.trans h)).trans
    (by linarith only [a.radius]))

end Ready

end
end IceEntropy.Lag
