module

public import IceEntropy.LagSwitch

/-! Two-sided comparison between the signed stack and the mixed scalar variational problem, with simultaneous control of every bottom primitive. -/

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
  {d : ℕ}

def alternating (d : ℕ) := stretch d phases

theorem cycles (d : ℕ) : Cycles (width d) (alternating d) := toggle d

theorem CanSwitch.lower (a : CanSwitch N T (width d) ε) (data : Data diamondCost R F M)
    (w : Sealed 0 1 1 (alternating d) T V) :
    ∃ U : P → ℝ, BoundedSlope U ∧ Period 1 0 U ∧ U 0 = 0 ∧
      (∀ i ≤ N, |Fast.primitive (V.b 0) i-(U 0-U (coord N i,0))| ≤ ε) ∧
      price N T (normalized M) U ≤ energy V (alternating d) T/N + ε := by
  obtain ⟨g,p⟩ := from_signed w
  obtain ⟨A,z,b,l⟩ := a g (alternating d) _ (cycles d)
  obtain ⟨U,u,e,y,f,h⟩ := represent data z (alternating d)
  refine ⟨U,u,e,y,?_,h.trans (l.trans (add_le_add_left
    (div_le_div_of_nonneg_right p (res_pos N).le) _))⟩
  intro i hi
  rw [← f i hi,abs_sub_comm]
  exact b i

theorem CanSwitch.upper (a : CanSwitch N T (width d) ε) (data : Data diamondCost R F M)
    (u : BoundedSlope U) (p : Period 1 0 U) :
    ∃ V : Flow (ZMod N), Free 0 1 1 (alternating d) T V ∧
      (∀ i ≤ N, |Fast.primitive (V.b 0) i-(U 0-U (coord N i,0))| ≤ ε) ∧
      energy V (alternating d) T/N ≤ price N T (normalized M) U + ε := by
  obtain ⟨A,g,y,e⟩ := from_mixed data u p N T (alternating d)
  obtain ⟨W,z,b,h⟩ := a g (alternating d) _ (cycles d).opposite
  have eq (σ : ℕ → Bool) : other (other σ) = σ := by funext k; simp [other]
  rw [eq,e] at h
  obtain ⟨v,t⟩ := to_signed z (alternating d)
  refine ⟨_,v,?_,(div_le_div_of_nonneg_right t (res_pos N).le).trans h⟩
  intro i hi
  have k := b i
  rw [y,primitive_neg,Fast.primitive_bottom (sample_presents _ 0 _) hi,neg_sub] at k
  exact k

end
end IceEntropy.Lag
