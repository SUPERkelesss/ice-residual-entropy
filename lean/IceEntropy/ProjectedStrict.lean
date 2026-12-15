module

public import IceEntropy.ProfileCharts
public import IceEntropy.PlanarCost
public import IceEntropy.InteriorSlice
public import IceEntropy.UniqueResponse
public import IceEntropy.PlanarResponse
import all IceEntropy.SquareCost

/-!
Entropy projected onto (b,j) is strictly convex except on the two
horizontal extreme sides. The proof permits linearity on all twelve
edges of the original hypersimplex.
-/

@[expose] public section
namespace IceEntropy.ProjectedStrict
open Set SquareCost FacetStrict ResponseLaw PlanarCost InteriorSlice
open AngularDomination (rect)
noncomputable section

def EdgeCost (C : Cost) (S : ℝ) : Prop :=
  (∀ x y z t, Feasible x y z t → C x y z t ≤ S) ∧
  (∀ x y z t, Feasible x y z t → OnEdge x y z t → C x y z t = S)

variable {C : Cost} {S : ℝ} {F : ℝ × ℝ → ℝ} {R : ℝ → ℝ → ℝ}
  {x y z t X Y Z T : ℝ}

theorem both_on_edge (he : SameEdge x y z t X Y Z T) :
    OnEdge x y z t ∧ OnEdge X Y Z T := by
  have same (u v : ℝ) (h : Shared u v) : Shared u u ∧ Shared v v := by
    obtain ⟨rfl,h⟩ := h
    exact ⟨⟨rfl,h⟩,⟨rfl,h⟩⟩
  unfold OnEdge SameEdge
  unfold SameEdge at he
  have h₁ := same x X
  have h₂ := same y Y
  have h₃ := same z Z
  have h₄ := same t T
  tauto

theorem inside (hc : CostContinuous C) (ho : Optimizes C R) (hf : Optimal C F)
    (laws : Laws C) (edge : EdgeCost C S) {p : ℝ × ℝ} (hp : p ∈ rect (1/2) 1)
    (hj : |p.2| < 1) : F p < S := by
  obtain ⟨x,y,z,hv,hj',hm,_⟩ := attained hc ho
    (show (p.1,p.2) ∈ EndpointAverage.Rectangle from ⟨abs_le.mp hp.1,abs_le.mp hp.2⟩)
  have e : p = (1/2+p.1-1/2,y-z) := Prod.ext (by dsimp; ring) hj'.symm
  rw [e,hf _ _ _ _ hv hm]
  exact below laws edge.1 hv hm (by rwa [hj'])

theorem strict (hc : CostContinuous C) (ho : Optimizes C R) (hf : Optimal C F)
    (laws : Laws C) (edge : EdgeCost C S) : ProfileCharts.StrictInside F := by
  intro p hp q hq ne alt
  obtain ⟨x,y,z,t,hv,ep,cp⟩ := optimal_lift hc ho hf hp
  obtain ⟨X,Y,Z,T,hV,eq,cq⟩ := optimal_lift hc ho hf hq
  rw [cp,cq]
  by_cases he : SameEdge x y z t X Y Z T
  · obtain ⟨e₁,e₂⟩ := both_on_edge he
    rw [edge.2 _ _ _ _ hv e₁,edge.2 _ _ _ _ hV e₂,show (S+S)/2=S by ring]
    obtain ⟨pl,pu⟩ := abs_le.mp hp.1
    obtain ⟨ql,qu⟩ := abs_le.mp hq.1
    obtain ⟨al,au⟩ := abs_le.mp hp.2
    obtain ⟨bl,bu⟩ := abs_le.mp hq.2
    apply inside hc ho hf laws edge
    · exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · change |(p.2+q.2)/2| < 1
      rw [abs_lt]
      rcases alt with hn|hi
      · rcases lt_or_gt_of_ne hn with hl | hl <;> constructor <;> linarith
      · rw [abs_lt] at hi
        constructor <;> linarith
  · have hz : (x,y,z,t) ≠ (X,Y,Z,T) := by
      rintro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact ne (ep.trans eq.symm)
    apply lt_of_le_of_lt _ (laws.strict _ _ _ _ _ _ _ _ hv hV hz he)
    have m := feasible_mix hv hV (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have e (x y : ℝ) : 1/2*x+1/2*y = (x+y)/2 := by ring
    simp only [e] at m
    rw [ep,eq]
    simp only
    rw [show (t-1/2+(T-1/2))/2=(t+T)/2-1/2 by ring,
      show (y-z+(Y-Z))/2=(y+Y)/2-(z+Z)/2 by ring]
    exact le_cost hc ho hf m

theorem bounded_cost {a b : ℝ} (c : Continuous F) (f : ConvexOn ℝ (rect a b) F) :
    ∃ D : ℝ, 0 ≤ D ∧ AngularDomination.Cost F a b D := by
  have hk : IsCompact (rect a b) := by
    rw [show rect a b = Icc (-a) a ×ˢ Icc (-b) b by
      ext p; exact and_congr abs_le abs_le]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn c.continuousOn
  refine ⟨2*|B|,by positivity,c,f,?_⟩
  intro p hp q hq
  have bp := hB p hp
  have bq := hB q hq
  rw [Real.norm_eq_abs] at bp bq
  linarith [le_abs_self (F p),neg_le_abs (F q),le_abs_self B]

end
end IceEntropy.ProjectedStrict
