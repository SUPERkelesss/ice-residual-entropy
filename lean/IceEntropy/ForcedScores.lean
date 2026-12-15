module

public import IceEntropy.OneSidedResponse

/-!
A strict inequality of scalar values is forced by one positive observation
on a fixed trace. The geometric realization of the trials, excess and
observations is separate from this compactness and separation argument.
-/

@[expose] public section
namespace IceEntropy.ForcedScores
open OneSidedResponse TransverseResponse
noncomputable section

/-- The common zero-force trial space with its local weak topology. -/
structure Problem where
  X : Type
  space : TopologicalSpace X
  E : X → ℝ
  v : ℕ → X → ℝ
  x₀ : X
  mix : Mixable E v
  lsc : @LowerSemicontinuous X ℝ space _ E
  tests : ∀ i, @Continuous X ℝ space _ (v i)
  lower : ∀ x, 0 ≤ E x
  compact : @IsCompact X space {x | E x ≤ E x₀}
  trace : ∀ i, v i x₀ = 0
  unique : ∀ x, E x ≤ E x₀ → (∀ i, v i x = 0) → x = x₀

attribute [instance] Problem.space

namespace Problem

variable (P : Problem)

def Optimal (n : ℕ) (w : ℕ → ℝ) (x : P.X) : Prop :=
  ∀ y, P.E x + ∑ i ∈ Finset.range n, w i * P.v i x ≤
       P.E y + ∑ i ∈ Finset.range n, w i * P.v i y

theorem linear_test (I : P.X → ℝ) (hI : Continuous I) (h : 0 < I P.x₀) :
    ∃ (n : ℕ) (w : ℕ → ℝ) (x : P.X), P.Optimal n w x ∧ 0 < I x := by
  by_contra! he
  exact h.not_ge (prescribed_le P.E I P.v P.x₀ P.mix P.lsc hI P.tests
    P.lower P.compact P.trace P.unique he)

/-- The comparison hypothesis is purely about scalar scores. It need
only hold at linear optima for finite lists of trace observations. -/
theorem force (I : P.X → ℝ) (hI : Continuous I) {t : ℝ} (ht : 0 ≤ t)
    (positive : 0 < I P.x₀)
    {D : Prop}
    (realize : ∀ (n : ℕ) (w : ℕ → ℝ) (x : P.X), P.Optimal n w x →
      ∃ d : Trials t (I x), D → ∀ k, d.A k ≤ d.B k) : ¬ D := by
  obtain ⟨n,w,x,hx,hp⟩ := P.linear_test I hI positive
  obtain ⟨d,hd⟩ := realize n w x hx
  exact fun h => hp.not_ge (nonpositive d ht (hd h))

end Problem

end
end IceEntropy.ForcedScores
