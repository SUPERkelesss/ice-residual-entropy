module

public import IceEntropy.ResponseLaw
public import IceEntropy.FacetStrict
import all IceEntropy.SquareCost

/-! The cost of the optimal planar lift. The response determines every
coordinate of the minimizer. Clipping only the two input coordinates
extends the resulting cost to a continuous function on the plane. -/

@[expose] public section
namespace IceEntropy.PlanarCost
open SquareCost FacetChoice ResponseLaw EndpointAverage Set
open AngularDomination (rect)
noncomputable section

def Optimal (C : Cost) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z t, Feasible x y z t → Minimizes C x y z t → F (t-1/2,y-z) = C x y z t

variable {C : Cost} {R : ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {x y z t : ℝ}

theorem project (hv : Feasible x y z t) : (t-1/2,y-z) ∈ Rectangle := by
  obtain ⟨_,⟨yl,yu⟩,⟨zl,zu⟩,⟨tl,tu⟩,_⟩ := hv
  change t-1/2 ∈ J ∧ y-z ∈ Icc (-1 : ℝ) 1
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private def clip (p : ℝ × ℝ) : ℝ × ℝ :=
  (max (-(1/2)) (min (1/2) p.1),max (-1) (min 1 p.2))

private theorem inside (p : ℝ × ℝ) : clip p ∈ Rectangle :=
  ⟨⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,
   ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩

private theorem fixed {p : ℝ × ℝ} (hp : p ∈ Rectangle) : clip p = p := by
  unfold clip
  rw [min_eq_right hp.1.2,max_eq_right hp.1.1,min_eq_right hp.2.2,max_eq_right hp.2.1]

private def coords (R : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let r := R p.1 p.2
  (1/2-p.1/3-r, 1/2-p.1/3+(r+p.2)/2, 1/2-p.1/3+(r-p.2)/2, 1/2+p.1)

private theorem recover (ho : Optimizes C R) (hv : Feasible x y z t)
    (hm : Minimizes C x y z t) : coords R (t-1/2,y-z) = (x,y,z,t) := by
  have he := ho x y z t hv hm
  have hs := hv.2.2.2.2
  simp only [coords,Prod.mk.injEq]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem exists_planar (hc : CostContinuous C) (ho : Optimizes C R) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ Optimal C F := by
  let eval := fun a : ℝ × ℝ × ℝ × ℝ => C a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨eval ∘ (coords R ∘ clip),?_,?_⟩
  · have cp : Continuous clip := by unfold clip; fun_prop
    have cr : Continuous (fun p => R (clip p).1 (clip p).2) :=
      (ResponseLaw.continuous hc ho).comp_continuous cp inside
    have cc : Continuous (coords R ∘ clip) := by
      simp only [Function.comp_def,coords]
      have h₀ : Continuous (fun x => 1/2 - (clip x).1/3) :=
        continuous_const.sub (cp.fst.div_const _)
      exact (h₀.sub cr).prodMk ((h₀.add ((cr.add cp.snd).div_const 2)).prodMk
        ((h₀.add ((cr.sub cp.snd).div_const 2)).prodMk (continuous_const.add cp.fst)))
    apply ContinuousOn.comp_continuous hc cc
    intro p
    obtain ⟨x,y,z,hv,hj,hm,_⟩ := attained hc ho
      (show ((clip p).1,(clip p).2) ∈ Rectangle from inside p)
    have he := recover ho hv hm
    rw [show 1/2+(clip p).1-1/2 = (clip p).1 by ring,hj,Prod.mk.eta] at he
    rw [Function.comp_apply,he]
    exact hv
  · intro x y z t hv hm
    rw [Function.comp_apply,Function.comp_apply,fixed (project hv),recover ho hv hm]

theorem le_cost (hc : CostContinuous C) (ho : Optimizes C R) (hf : Optimal C F)
    (hv : Feasible x y z t) : F (t-1/2,y-z) ≤ C x y z t := by
  obtain ⟨X,Y,Z,hv',hj,hm,_⟩ := attained hc ho (project hv)
  rw [show 1/2+(t-1/2) = t by ring] at hv' hm
  rw [← hj,hf X Y Z t hv' hm]
  exact hm x y z hv hj.symm

theorem feasible_mix {X Y Z T a b : ℝ} (h : Feasible x y z t) (H : Feasible X Y Z T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Feasible (a*x+b*X) (a*y+b*Y) (a*z+b*Z) (a*t+b*T) := by
  have mix {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      a*u+b*v ∈ Icc (0 : ℝ) 1 := (convex_Icc (𝕜 := ℝ) _ _) hu hv ha hb hab
  obtain ⟨hx,hy,hz,ht,hs⟩ := h
  obtain ⟨hX,hY,hZ,hT,hS⟩ := H
  refine ⟨mix hx hX,mix hy hY,mix hz hZ,mix ht hT,?_⟩
  linarith only [congrArg (a * ·) hs,congrArg (b * ·) hS,hab]

theorem optimal_lift (hc : CostContinuous C) (ho : Optimizes C R) (hf : Optimal C F)
    {p : ℝ × ℝ} (hp : p ∈ rect (1/2) 1) :
    ∃ x y z t, Feasible x y z t ∧ p = (t-1/2,y-z) ∧ F p = C x y z t := by
  obtain ⟨x,y,z,hv,hj,hm,_⟩ := attained hc ho
    (show (p.1,p.2) ∈ Rectangle from ⟨abs_le.mp hp.1,abs_le.mp hp.2⟩)
  have he : p = (1/2+p.1-1/2,y-z) := Prod.ext (by dsimp; ring) hj.symm
  exact ⟨x,y,z,_,hv,he,(congrArg F he).trans (hf _ _ _ _ hv hm)⟩

theorem convex (hc : CostContinuous C) (ho : Optimizes C R) (hf : Optimal C F)
    (laws : FacetStrict.Laws C) : ConvexOn ℝ (rect (1/2) 1) F := by
  constructor
  · have eq : rect (1/2) 1 = Rectangle := by
      ext p
      exact and_congr abs_le abs_le
    rw [eq]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  intro p hp q hq a b ha hb hab
  obtain ⟨x,y,z,t,hv,rfl,ep⟩ := optimal_lift hc ho hf hp
  obtain ⟨X,Y,Z,T,hV,rfl,eq⟩ := optimal_lift hc ho hf hq
  have h := le_cost hc ho hf (feasible_mix hv hV ha hb hab)
  rw [ep,eq]
  rw [show a • (t-1/2,y-z) + b • (T-1/2,Y-Z) =
    (a*t+b*T-1/2,a*y+b*Y-(a*z+b*Z)) by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      · linarith
      · ring]
  exact h.trans (laws.convex _ _ _ _ _ _ _ _ hv hV a b ha hb hab)

end
end IceEntropy.PlanarCost
