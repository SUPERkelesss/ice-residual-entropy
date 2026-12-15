module

public import IceEntropy.LagPhase
public import IceEntropy.LagSplit

/-! Sample a scalar height into opposite phases, or merge coinciding phases into an admissible physical flow. -/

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

open StepProblem (normalized BoundedSlope)
open ScalarGrid (Valid sample stencil stencil_mem price sample_valid sample_presents
  state total_eq total_zmod)
def other (σ : ℕ → Bool) := fun k => !σ k

theorem from_mixed (d : Data diamondCost R F M) (u : BoundedSlope U)
    (p : PlaneClass.Period 1 0 U) (N T : ℕ) [NeZero N] (σ : ℕ → Bool) :
    ∃ A : Split N, Good T A ∧ A.b 0 = -(sample N U).b 0 ∧
      payment A σ (other σ) T/N = price N T (normalized M) U := by
  let J := sample N U
  have h := sample_valid p u N T
  have z (k : ℕ) (x : ZMod N) : (J.b (k+1) x,J.j k x) ∈ MixedSquare.square :=
    stencil_mem u x.val k
  choose a v ha hv e f using fun k x => opposite_eq d (σ k) (z k x).1 (z k x).2
  let A : Split N := ⟨fun k => -J.b k,a,v⟩
  refine ⟨A,⟨?_,?_,fun k _ => ha k,fun k _ => hv k,?_⟩,rfl,?_⟩
  · simp only [A,Pi.neg_apply,expect_neg_distrib,show (𝔼 x, J.b 0 x) = 0 from h.mass,neg_zero]
  · intro k hk x
    rw [show A.b k x = -J.b k x from rfl,abs_neg]
    exact h.bd k hk x
  · intro k hk x
    have w : J.b k x = J.b (k+1) x + diff 1 (J.j k) x := by
      simpa only [diff,sub_zero,sub_self,add_zero,one_mul] using h.div k hk x
    simp only [A,mid,Pi.neg_apply,diff,e]
    unfold diff at w
    linarith only [w]
  rw [paid,← total_zmod N T (fun k x => share (σ k) (other σ k) (A.b (k+1) x)
    (A.a k x) (A.v k x))]
  apply total_eq
  intro i hi k hk
  rw [← (sample_presents N T U).state_eq hi hk]
  exact f _ _

def signed (A : Split N) : Flow (ZMod N) := ⟨A.b,0,mid A⟩

theorem to_signed (g : Good T A) (σ : ℕ → Bool) :
    Free 0 1 1 σ T (signed A) ∧ energy (signed A) σ T ≤ payment A σ σ T := by
  refine ⟨⟨?_,?_,g.bound 0 (Nat.zero_le _)⟩,?_⟩
  · intro k hk p
    simpa only [signed,diff,sub_zero,sub_self,zero_add,one_mul] using g.div k hk p
  · exact fun k hk p => mem _ (g.bound _ hk _) (mid_bound (g.left _ hk p) (g.right _ hk p))
  rw [paid,energy]
  refine sum_le_sum fun k hk => expect_le_expect fun p _ => ?_
  have a := mem_range.mp hk
  exact same_le (g.bound _ a p) (g.left _ a p) (g.right _ a p)

end
end IceEntropy.Lag
