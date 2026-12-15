module

public import IceEntropy.ProjectedStrict
import all IceEntropy.SquareCost

/-!
Build all three two-variable costs and the response from a single
four-variable cost on the hypersimplex. The arbitrary continuous
extensions have no role in optimization outside the rectangles.
-/

@[expose] public section
namespace IceEntropy.DerivedDensities
open Set SquareCost FacetStrict ProjectedStrict PlanarCost MixedSquare ResponseLaw
open AngularDomination (rect)
noncomputable section

structure Bulk (C : Cost) (S : ℝ) : Prop where
  continuous : CostContinuous C
  convex : Laws C
  edge : EdgeCost C S
  complement : ∀ x y z t : ℝ, SquareCost.Feasible x y z t →
    C (1-x) (1-y) (1-z) (1-t) = C x y z t
  facet : FacetChoice.FacetFormula C S

def slice (C : Cost) (p : Point) := D C p.1 p.2

structure Data (C : Cost) (R : ℝ → ℝ → ℝ) (F M : Point → ℝ) : Prop where
  response : PlanarResponse.Density C R
  projection : PlanarCost.Optimal C F
  mixed : MixedSquare.Optimal (slice C) M
  costF : ∃ D : ℝ, 0 ≤ D ∧ AngularDomination.Cost F (1/2) 1 D
  costM : ∃ D : ℝ, 0 ≤ D ∧ AngularDomination.Cost M (1/2) (1/2) D
  strictF : ProfileCharts.StrictInside F
  strictM : MixedSquare.Strict M

variable {C : Cost} {S : ℝ} {R : ℝ → ℝ → ℝ}

theorem swap_last (law : Laws C) {x y z t : ℝ} (h : SquareCost.Feasible x y z t) :
    C x z y t = C x y z t := by
  obtain ⟨hx,hy,hz,ht,hs⟩ := h
  have h₁ : SquareCost.Feasible z x y t := ⟨hz,hx,hy,ht,by linarith⟩
  rw [← law.swap z x y t h₁,← law.cycle x y z t ⟨hx,hy,hz,ht,hs⟩]

theorem density (h : Bulk C S) (ho : Optimizes C R) : PlanarResponse.Density C R := by
  refine ⟨h.continuous,ho,⟨S,h.facet⟩,averaging h.convex,?_⟩
  intro a b c hf
  obtain ⟨ha,hb,hc,ht,hs⟩ := hf
  have he := h.complement a c b (1/2) ⟨ha,hc,hb,ht,by linarith⟩
  rw [show (1:ℝ) - 1/2 = 1/2 by ring] at he
  exact he.trans (swap_last h.convex ⟨ha,hb,hc,ht,hs⟩)

theorem square_extension (h : Bulk C S) :
    ∃ D' : Point → ℝ, Continuous D' ∧ EqOn D' (slice C) square := by
  let r (x : ℝ) := max (-(1/2)) (min (1/2) x)
  let clip (p : Point) := (r p.1,r p.2)
  have bound (p : Point) : clip p ∈ square := by
    have b (x : ℝ) : |r x| ≤ 1/2 := abs_le.mpr
      ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
    exact ⟨b _,b _⟩
  have fix (p : Point) (hp : p ∈ square) : clip p = p := by
    unfold clip r
    rw [min_eq_right (abs_le.mp hp.1).2,max_eq_right (abs_le.mp hp.1).1,
      min_eq_right (abs_le.mp hp.2).2,max_eq_right (abs_le.mp hp.2).1]
  refine ⟨slice C ∘ clip,?_,fun p hp => by rw [Function.comp_apply,fix p hp]⟩
  let g (p : Point) := (1/2-(clip p).2,1/2+((clip p).2-(clip p).1)/2,
    1/2+((clip p).2-(clip p).1)/2,1/2+(clip p).1)
  have cg : Continuous g := by unfold g clip r; fun_prop
  exact h.continuous.comp_continuous cg (fun p => feasible_D (bound p))

theorem mixed (h : Bulk C S) :
    ∃ M : Point → ℝ, Continuous M ∧ MixedSquare.Optimal (slice C) M ∧
      MixedSquare.Strict M ∧ ConvexOn ℝ square M := by
  obtain ⟨f,cf,eq⟩ := square_extension h
  have cv := convex_D h.convex
  have st : MixedSquare.Strict (slice C) := fun _ hp _ hq hn => strict_D h.convex hp hq hn
  obtain ⟨M,cm,hm⟩ := MixedSquare.continuous_min cf
  have of : MixedSquare.Optimal (slice C) M := by
    intro x hx
    have e (v : ℝ) (hv : MixedSquare.Feasible x v) :
        energy f x v = energy (slice C) x v := by
      unfold energy
      rw [eq (show (x.1,v+x.2) ∈ square from ⟨hx.1,hv.1⟩),
        eq (show (x.1,v-x.2) ∈ square from ⟨hx.1,hv.2⟩)]
    obtain ⟨⟨v,hv,he⟩,low⟩ := hm x hx
    exact ⟨⟨v,hv,he.trans (e v hv)⟩,fun t ht => (low t ht).trans_eq (e t ht)⟩
  exact ⟨M,cm,of,MixedSquare.strict cv st of,MixedSquare.convex cv of⟩

theorem derive (h : Bulk C S) :
    ∃ (R : ℝ → ℝ → ℝ) (F M : Point → ℝ), Data C R F M := by
  obtain ⟨R,ho⟩ := UniqueResponse.exists_response h.convex
  obtain ⟨F,cf,hf⟩ := exists_planar h.continuous ho
  obtain ⟨M,cm,hm,st,cv⟩ := mixed h
  exact ⟨R,F,M,density h ho,hf,hm,
    bounded_cost cf (PlanarCost.convex h.continuous ho hf h.convex),
    bounded_cost cm cv,ProjectedStrict.strict h.continuous ho hf h.convex h.edge,st⟩

end
end IceEntropy.DerivedDensities
