module

public import IceEntropy.FastSeal
public import IceEntropy.FastStrict

/-! The free scalar value can be tested by a strictly interior scalar trial that returns to its own mean. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Localize
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem improve (a : Interior B g h) (k : Tame q D)
    (cap : CanSeal N H g D ε) (hr : 0 ≤ r) (l : r ≤ h)
    (small : D*(r/h) ≤ ε) (v : Scalar up (H*N) B V) :
    ∃ W, Trial up (H*N) B r W ∧ score q W up (H*N) B g ≤ score q V up (H*N) B g + 2*ε := by
  rcases le_total D (score q V up (H*N) B g) with d|d
  · have t := flat_trial (a.margin.trans (sub_le_sub_left l _)) hr (l.trans a.small) a.rho N up (H*N)
    have nn := mul_nonneg k.nn (div_nonneg hr a.pos.le)
    refine ⟨_,t,?_⟩
    rw [score_flat]
    linarith only [(k.cost (fun _ => B) (fun _ => a.bound)).2,d,nn,small]
  have e : excess V up (H*N) B g ≤ D := by
    unfold score at d
    linarith only [d,(k.cost _ v.free.base).1]
  obtain ⟨P,u,o,b,y⟩ := cap a v e
  obtain ⟨W,p,t⟩ := improve_margin u o a k hr l
  refine ⟨W,p,?_⟩
  unfold score at t ⊢
  rw [b] at t
  linarith only [t,y,small]

end
end IceEntropy.Fast
