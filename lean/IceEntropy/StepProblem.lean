module

public import IceEntropy.PlaneStrictBoth
public import IceEntropy.PlanePyramid
public import IceEntropy.DensityParity

/-! The slow excitation as a prescribed central height on a vertical strip.
One point fixes the amplitude. A supporting line recovers its force later. -/

@[expose] public section
namespace IceEntropy.StepProblem
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneClass
noncomputable section
variable {a : ℝ} {U V L M : P → ℝ}

abbrev interval := Ico (-1/4 : ℝ) (1/4)
abbrev strip := interval ×ˢ (univ : Set ℝ)
abbrev half := interval ×ˢ Ioi (0 : ℝ)
abbrev BoundedSlope := Lip (1/2) (1/2)

structure Medium (L : P → ℝ) : Prop where
  mat : Material (1/2) (1/2) L
  zero : L (0,0) = 0
  strict : MixedSquare.Strict L
  even : ∀ p ∈ rect (1/2) (1/2), L (p.1,-p.2) = L p
  neg : ∀ p ∈ rect (1/2) (1/2), L (-p) = L p

def normalized (M : P → ℝ) (p : P) := M p - M (0,0)

theorem Medium.horizontal (m : Medium L) (p : P) (hp : p ∈ rect (1/2) (1/2)) :
    L (-p.1,p.2) = L p := by
  have q : (p.1,-p.2) ∈ rect (1/2) (1/2) := ⟨hp.1,by rw [abs_neg]; exact hp.2⟩
  simpa only [Prod.neg_mk,neg_neg] using (m.neg _ q).trans (m.even _ hp)

open DerivedDensities in
theorem medium {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ} {S : ℝ} {F : P → ℝ}
    (hc : Bulk C S) (hd : Data C R F M) : Medium (normalized M) := by
  obtain ⟨_,_,c⟩ := hd.costM
  have st : MixedSquare.Strict (normalized M) := by
    intro p hp q hq ne
    unfold normalized
    linarith only [hd.strictM p hp q hq ne]
  refine ⟨⟨by norm_num,by norm_num,c.continuous.sub continuous_const,
    ⟨c.convex.1,?_⟩,?_,fun p hp q hq he => st _ hp _ hq (fun e => he (congrArg Prod.snd e))⟩,
    sub_self _,st,?_,?_⟩
  · intro x hx y hy s t hs ht he
    have e := c.convex.2 hx hy hs ht he
    simp only [normalized,smul_eq_mul] at *
    linarith only [e,congrArg (· * M (0,0)) he]
  · intro p hp
    have nq : -p ∈ rect (1/2) (1/2) := by
      simpa only [rect,mem_ofPred,Prod.fst_neg,Prod.snd_neg,abs_neg] using hp
    have h := c.convex.2 hp nq (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [smul_neg,add_neg_cancel,m_neg hc hd _ hp,smul_eq_mul] at h
    change 0 ≤ M p - M 0
    linarith
  · intro p hp
    unfold normalized
    rw [m_even hd _ hp]
  · intro p hp
    unfold normalized
    rw [m_neg hc hd _ hp]

structure Pinned (a : ℝ) (U : P → ℝ) : Prop where
  lip : BoundedSlope U
  center : U (0,0) = a
  sides : ∀ z, U (-1/4,z) = 0 ∧ U (1/4,z) = 0

def Solution (L : P → ℝ) (a : ℝ) (U : P → ℝ) :=
  Least L strip {V | Pinned a V} U

theorem Solution.pin (h : Solution L a U) : Pinned a U := h.1
theorem Solution.finite (h : Solution L a U) : FiniteCost L strip U := h.2.1

theorem exists_solution (m : Medium L) (ha : a ∈ Icc 0 (1/8)) :
    ∃ U, Solution L a U := by
  apply exists_least (A := {W | Pinned a W}) m.mat
    (measurableSet_Ico.prod MeasurableSet.univ)
    (fun _ (h : Pinned _ _) => h.lip) (M := |a|)
  · intro W (h : Pinned a W)
    exact le_of_eq (congrArg abs h.center)
  · intro F U (h : ∀ n, Pinned a (F n)) l
    refine ⟨Lip.limit (fun n => (h n).lip) l,?_,?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq (l (0,0)) tendsto_const_nhds
        (.of_forall fun n => (h n).center)
    · intro z
      exact ⟨tendsto_nhds_unique_of_eventuallyEq (l (-1/4,z)) tendsto_const_nhds
        (.of_forall fun n => ((h n).sides z).1),
        tendsto_nhds_unique_of_eventuallyEq (l (1/4,z)) tendsto_const_nhds
        (.of_forall fun n => ((h n).sides z).2)⟩
  · obtain ⟨h,c,s,i⟩ := pyramid_data m.mat m.zero ha
    exact ⟨_,⟨h,c,s⟩,i⟩

theorem Solution.unique (m : Medium L) (h : Solution L a U) (k : Solution L a V) :
    ∀ x ∈ Icc (-1/4 : ℝ) (1/4), ∀ z, U (x,z) = V (x,z) := by
  have u := h.pin
  have v := k.pin
  have s : Pinned a (fun p => (U p+V p)/2) := by
    refine ⟨u.lip.mid v.lip,?_,?_⟩
    · rw [u.center,v.center]
      ring
    · intro z
      simp only [(u.sides z).1,(v.sides z).1,(u.sides z).2,(v.sides z).2,add_zero,zero_div,and_self]
  have e := least_horiz m.mat m.strict h k u.lip v.lip s
  exact eq_on_full u.lip v.lip m.mat.x.le m.mat.z.le (by norm_num)
    (fun z => (u.sides z).1.trans (v.sides z).1.symm) e

theorem Solution.competitor (m : Medium L) (h : Solution L a U)
    (v : Pinned a V) (i : FiniteCost L strip V) (le : energy L strip V ≤ energy L strip U) :
    ∀ x ∈ Icc (-1/4 : ℝ) (1/4), ∀ z, U (x,z) = V (x,z) :=
  h.unique m ⟨v,i,fun W hw iw => le.trans (h.2.2 W hw iw)⟩

end
end IceEntropy.StepProblem
