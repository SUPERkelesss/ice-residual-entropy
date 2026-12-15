module

public import IceEntropy.GibbsStrict
public import IceEntropy.DerivedDensities
import all IceEntropy.SquareCost
import Mathlib.Tactic.FinCases

/-! The four-coordinate cost used by the continuum problems, constructed
from the pressure of the finite diamond cubes. All values are per cell. -/

@[expose] public section
namespace IceEntropy.PairGraph
open Set FacetStrict SquareCost
noncomputable section
variable {x y z t X Y Z T : ℝ}

/-- The complement fixes the unique zero-field maximizing current. -/
theorem entropy_center : entropy (fun _ => 1/2) = bulkP 0 := by
  obtain ⟨a,ha⟩ := contact_exists 0
  have h : 1-a ∈ contacts 0 := by simpa using complement_contact ha
  have e : a = fun _ => 1/2 := by
    funext i
    have v := congrFun (contact_unique ha h) i
    simp only [Pi.sub_apply,Pi.one_apply] at v
    linarith
  simpa [work,e] using (contact_iff ha.1).mp ha

def diamondCost : Cost := fun x y z t => bulkP 0 - entropy ![x,y,z,t]

theorem feasible_mem (h : Feasible x y z t) : (![x,y,z,t] : Tilt) ∈ domain := by
  obtain ⟨hx,hy,hz,ht,hs⟩ := h
  refine ⟨fun i => ?_,?_⟩
  · fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact ht
  rw [Fin.sum_univ_four]
  exact hs

theorem diamondCost_nonneg (h : Feasible x y z t) : 0 ≤ diamondCost x y z t :=
  sub_nonneg.mpr (entropy_max (feasible_mem h))

theorem diamondCost_zero (h : Feasible x y z t) :
    diamondCost x y z t = 0 ↔ (x,y,z,t) = (1/2,1/2,1/2,1/2) := by
  have center : (![1/2,1/2,1/2,1/2] : Tilt) = fun _ => 1/2 := by
    funext i; fin_cases i <;> rfl
  have hc : entropy ![1/2,1/2,1/2,1/2] = bulkP 0 := by rw [center,entropy_center]
  constructor
  · intro eq
    have e := (sub_eq_zero.mp eq).symm
    have m := feasible_mem h
    have k : (![1/2,1/2,1/2,1/2] : Tilt) ∈ domain :=
      feasible_mem (by norm_num [Feasible])
    have a := (contact_iff (h := 0) m).mpr (by simp [work,e])
    have b := (contact_iff (h := 0) k).mpr (by rw [hc]; simp [work])
    have d := contact_unique a b
    exact Prod.ext (congrFun d 0) (Prod.ext (congrFun d 1)
      (Prod.ext (congrFun d 2) (congrFun d 3)))
  intro eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact sub_eq_zero.mpr hc.symm

private theorem edge_iff (a b : Tilt) :
    SameEdge (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) ↔
    ∃ i j, i ≠ j ∧ Shared (a i) (b i) ∧ Shared (a j) (b j) := by
  constructor
  · rintro (⟨l|l,r|r⟩ | ⟨l,r⟩ | ⟨l,r⟩)
    · exact ⟨0,1,by decide,l,r⟩
    · exact ⟨0,2,by decide,l,r⟩
    · exact ⟨3,1,by decide,l,r⟩
    · exact ⟨3,2,by decide,l,r⟩
    · exact ⟨0,3,by decide,l,r⟩
    · exact ⟨1,2,by decide,l,r⟩
  rintro ⟨i,j,ne,l,r⟩
  unfold SameEdge
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | (simp at l r; tauto)

private theorem diamond_laws : Laws diamondCost := by
  constructor
  · intro x y z t X Y Z T h k a b ha hb hab
    have l := entropy_mix (feasible_mem h) (feasible_mem k) ha hb hab
    have e : mix a b ![x,y,z,t] ![X,Y,Z,T] =
        ![a*x+b*X,a*y+b*Y,a*z+b*Z,a*t+b*T] := by funext i; fin_cases i <;> rfl
    rw [e] at l
    unfold diamondCost
    linarith only [l,congrArg (fun u => u*bulkP 0) hab]
  · intro x y z t X Y Z T h k ne off
    have d : (![x,y,z,t] : Tilt) ≠ ![X,Y,Z,T] := fun e => ne
      (Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1)
        (Prod.ext (congrFun e 2) (congrFun e 3))))
    have l := entropy_strict (feasible_mem h) (feasible_mem k) d
      (fun i j n u v => off ((edge_iff ![x,y,z,t] ![X,Y,Z,T]).mpr ⟨i,j,n,u,v⟩))
    have e : midpoint ![x,y,z,t] ![X,Y,Z,T] =
        ![(x+X)/2,(y+Y)/2,(z+Z)/2,(t+T)/2] := by funext i; fin_cases i <;> rfl
    rw [e] at l
    unfold diamondCost
    linarith only [l]
  · intro x y z t h
    have e : (![x,y,z,t] : Tilt) ∘ Equiv.swap 0 1 = ![y,x,z,t] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    unfold diamondCost
    rw [← e,swap_entropy _ _ (feasible_mem h)]
  · intro x y z t h
    have e : ((![x,y,z,t] : Tilt) ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1 = ![z,x,y,t] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    unfold diamondCost
    rw [← e,swap_entropy _ _ (permute_mem _ (feasible_mem h)),swap_entropy _ _ (feasible_mem h)]

/-- No abstract density assumptions remain for the diamond bulk. -/
theorem diamond_bulk : DerivedDensities.Bulk diamondCost (bulkP 0) := by
  refine ⟨?_,diamond_laws,⟨?_,?_⟩,?_,?_⟩
  · let v := fun a : ℝ × ℝ × ℝ × ℝ => (![a.1,a.2.1,a.2.2.1,a.2.2.2] : Tilt)
    have cv : Continuous v := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [v] <;> fun_prop
    exact continuousOn_const.sub (entropy_continuous.comp cv.continuousOn
      (fun _ h => feasible_mem h))
  · exact fun _ _ _ _ h => sub_le_self _ (entropy_nonneg (feasible_mem h))
  · intro x y z t h u
    obtain ⟨i,j,n,l,r⟩ := (edge_iff ![x,y,z,t] ![x,y,z,t]).mp u
    rw [diamondCost,entropy_edge (feasible_mem h) n l r,sub_zero]
  · intro x y z t h
    have e : (1 : Tilt) - ![x,y,z,t] = ![1-x,1-y,1-z,1-t] := by
      funext i; fin_cases i <;> rfl
    unfold diamondCost
    rw [← e,entropy_complement (feasible_mem h)]
  · intro x y z h
    exact congrArg (bulkP 0 - ·) (Honey.face_entropy ⟨feasible_mem h,rfl⟩)

end
end IceEntropy.PairGraph
