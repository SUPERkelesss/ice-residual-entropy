module

public import IceEntropy.LagConversions

/-! The negative scalar height makes the physical vertical flux equal to minus its horizontal slope, including at the bottom. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
open StepProblem (normalized BoundedSlope)
open ScalarGrid (Valid sample stencil stencil_mem price sample_valid sample_presents
  state total_eq total_zmod total_mono coord)
open PlaneClass (Period)
noncomputable section

variable {N T k m s i : ℕ} [NeZero N] {σ τ : ℕ → Bool}
  {A : Split N} {V : Flow (ZMod N)} {r ε c : ℝ} {R : ℝ → ℝ → ℝ} {F M U : P → ℝ}

def reverse (A : Split N) : Flow (ZMod N) := ⟨-A.b,-mid A,0⟩

theorem to_mixed (g : Good T A) : Valid (1/2) (1/2) 0 T (reverse A) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [reverse,Pi.neg_apply,expect_neg_distrib,g.mass,neg_zero]
  · intro k hk x
    simpa only [reverse,Pi.neg_apply,abs_neg] using g.bound k hk x
  · intro k hk x
    simp only [reverse,Pi.neg_apply,abs_neg]
    exact mid_bound (g.left _ hk x) (g.right _ hk x)
  intro k hk p
  simp only [reverse,diff,Pi.neg_apply,sub_zero,sub_self,add_zero,one_mul,g.div k hk]
  ring

theorem primitive_neg (b : ZMod N → ℝ) (i : ℕ) :
    Fast.primitive (-b) i = -Fast.primitive b i := by
  simp only [Fast.primitive,dot,Pi.neg_apply,mul_neg,expect_neg_distrib]

theorem represent (d : Data diamondCost R F M) (g : Good T A) (σ : ℕ → Bool) :
    ∃ U : P → ℝ, BoundedSlope U ∧ Period 1 0 U ∧ U 0 = 0 ∧
      (∀ i ≤ N, Fast.primitive (A.b 0) i = U 0-U (coord N i,0)) ∧
      price N T (normalized M) U ≤ payment A σ (other σ) T/N := by
  obtain ⟨U,u,p,z,v⟩ := (to_mixed g).represent (by norm_num) (by norm_num)
  refine ⟨U,u,p,z,?_,?_⟩
  · intro i hi
    have h := Fast.primitive_bottom v hi
    change Fast.primitive (-(A.b 0)) i = _ at h
    rw [primitive_neg] at h
    linarith only [h]
  rw [paid,← total_zmod N T (fun k x => share (σ k) (other σ k) (A.b (k+1) x)
    (A.a k x) (A.v k x))]
  apply total_mono
  intro i hi k hk
  rw [← v.state_eq hi hk]
  exact opposite_le d _ (g.bound _ hk _) (g.left _ hk _) (g.right _ hk _)

end
end IceEntropy.Lag
