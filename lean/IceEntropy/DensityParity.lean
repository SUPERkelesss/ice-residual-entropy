module

public import IceEntropy.DerivedDensities
import all IceEntropy.SquareCost

public section
namespace IceEntropy.DerivedDensities
open AngularDomination (rect)
open MixedSquare

variable {C : SquareCost.Cost} {S : ℝ} {R : ℝ → ℝ → ℝ} {F M : Point → ℝ}
  (h : Bulk C S) (k : Data C R F M)

private theorem flip_mem {a b : ℝ} {p : Point} (hp : p ∈ rect a b) :
    (p.1,-p.2) ∈ rect a b := ⟨hp.1,by simpa only [abs_neg] using hp.2⟩

include h k in
theorem f_even (p : Point) (hp : p ∈ rect (1/2) 1) : F (p.1,-p.2) = F p := by
  have aux (q : Point) (hq : q ∈ rect (1/2) 1) : F (q.1,-q.2) ≤ F q := by
    obtain ⟨x,y,z,t,hv,rfl,he⟩ := PlanarCost.optimal_lift h.continuous k.response.optimal
      k.projection hq
    have hs : SquareCost.Feasible x z y t :=
      ⟨hv.1,hv.2.2.1,hv.2.1,hv.2.2.2.1,by linarith [hv.2.2.2.2]⟩
    simp only [neg_sub, he]
    exact (PlanarCost.le_cost h.continuous k.response.optimal k.projection hs).trans_eq
      (swap_last h.convex hv)
  exact le_antisymm (aux p hp) (by simpa using aux _ (flip_mem hp))

include k in
theorem m_even (p : Point) (hp : p ∈ rect (1/2) (1/2)) : M (p.1,-p.2) = M p := by
  have aux (q : Point) (hq : q ∈ square) : M (q.1,-q.2) ≤ M q := by
    obtain ⟨v,hv,he⟩ := (k.mixed q hq).1
    have ht : Feasible (q.1,-q.2) v := by
      simpa only [Feasible, sub_neg_eq_add, ← sub_eq_add_neg] using And.intro hv.2 hv.1
    refine ((k.mixed _ (flip_mem hq)).2 v ht).trans_eq ?_
    rw [he]
    simp only [energy, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  exact le_antisymm (aux p hp) (by simpa using aux _ (flip_mem hp))

include h in
theorem slice_neg (p : Point) (hp : p ∈ square) : slice C (-p) = slice C p := by
  have e := h.complement _ _ _ _ (FacetStrict.feasible_D hp)
  unfold slice SquareCost.D
  rw [← e]
  dsimp only [Prod.fst_neg, Prod.snd_neg]
  congr 1 <;> ring

private theorem neg_mem {p : Point} (hp : p ∈ square) : -p ∈ square :=
  ⟨by simpa only [Prod.fst_neg, abs_neg] using hp.1,
    by simpa only [Prod.snd_neg, abs_neg] using hp.2⟩

include h k in
theorem m_neg (p : Point) (hp : p ∈ rect (1/2) (1/2)) : M (-p) = M p := by
  have aux (q : Point) (hq : q ∈ square) : M (-q) ≤ M q := by
    obtain ⟨v,hv,he⟩ := (k.mixed q hq).1
    have ea : -v + (-q).2 = -(v+q.2) := by simp [add_comm]
    have es : -v - (-q).2 = -(v-q.2) := by simp; ring
    have ht : Feasible (-q) (-v) := by
      unfold Feasible
      rw [ea,es,abs_neg,abs_neg]
      exact hv
    refine ((k.mixed _ (neg_mem hq)).2 (-v) ht).trans_eq ?_
    rw [he,energy,energy,ea,es]
    exact congrArg (fun x : ℝ => x/2) (congrArg₂ (· + ·)
      (slice_neg h (q.1,v+q.2) ⟨hq.1,hv.1⟩) (slice_neg h (q.1,v-q.2) ⟨hq.1,hv.2⟩))
  exact le_antisymm (aux p hp) (by simpa using aux _ (neg_mem hp))

end IceEntropy.DerivedDensities
