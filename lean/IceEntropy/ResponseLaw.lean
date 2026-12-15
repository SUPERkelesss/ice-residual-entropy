module

public import IceEntropy.EndpointAverage
public import IceEntropy.FacetChoice
public import Mathlib.Topology.Maps.Proper.Basic
import all IceEntropy.SquareCost

/-! Optimizing the physical slice. The clipping map gives continuous
trial states on a fixed compact search interval. The graph of the
minimum is closed there, so its projection against any closed response
test is closed. -/

@[expose] public section
namespace IceEntropy.ResponseLaw
open FacetChoice EndpointAverage SquareCost Set
noncomputable section

def CostContinuous (C : Cost) : Prop :=
  ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => C a.1 a.2.1 a.2.2.1 a.2.2.2)
    {a | Feasible a.1 a.2.1 a.2.2.1 a.2.2.2}

/-- At fixed t and y-z, r determines x and hence the whole triple.
Thus this condition encodes uniqueness. Existence is proved below. -/
def Optimizes (C : Cost) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z t, Feasible x y z t → Minimizes C x y z t →
    R (t-1/2) (y-z) = (y+z-2*x)/3

variable {C : Cost} {R : ℝ → ℝ → ℝ}

private abbrev P := ↥Rectangle
private abbrev U := ↥(Icc (0 : ℝ) 1)
private abbrev T := P × U

private def lo (p : P) := max 0 (|p.val.2| - 1/2 - p.val.1)
private def hi (p : P) := min 1 (3/2 - p.val.1 - |p.val.2|)
private def X (q : T) := max (lo q.1) (min (hi q.1) q.2.val)
private def Y (q : T) := (3/2 - q.1.val.1 - X q + q.1.val.2)/2
private def Z (q : T) := (3/2 - q.1.val.1 - X q - q.1.val.2)/2
private def V (q : T) := 1/2 + q.1.val.1

private theorem valid (q : T) : Feasible (X q) (Y q) (Z q) (V q) := by
  obtain ⟨⟨bl,bu⟩,hj⟩ := q.1.property
  have ja : |q.1.val.2| ≤ 1 := abs_le.mpr hj
  have jl := neg_le_abs q.1.val.2
  have ju := le_abs_self q.1.val.2
  have order : lo q.1 ≤ hi q.1 := by
    unfold lo hi
    apply max_le <;> apply le_min <;> linarith
  have xl : lo q.1 ≤ X q := le_max_left _ _
  have xu : X q ≤ hi q.1 := max_le order (min_le_left _ _)
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp xl
  obtain ⟨u₁,u₂⟩ := le_min_iff.mp xu
  unfold Feasible Y Z V
  refine ⟨⟨l₁,u₁⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith

private def loss (C : Cost) (q : T) := C (X q) (Y q) (Z q) (V q)

private theorem loss_cont (hc : CostContinuous C) : Continuous (loss C) := by
  have hx : Continuous X := by unfold X lo hi; fun_prop
  let F : T → ℝ × ℝ × ℝ × ℝ := fun q => (X q,Y q,Z q,V q)
  have cf : Continuous F := by unfold F Y Z V; fun_prop
  exact ContinuousOn.comp_continuous hc cf (fun q => valid q)

private theorem realizes (q : T) (hm : ∀ u : U, loss C q ≤ loss C (q.1,u)) :
    Minimizes C (X q) (Y q) (Z q) (V q) := by
  intro a b c h hdiff
  obtain ⟨ha,⟨bl,bu⟩,⟨cl,cu⟩,_,hs⟩ := h
  unfold V at hs
  unfold Y Z at hdiff
  let u : U := ⟨a,ha⟩
  have l : lo q.1 ≤ a := by
    apply max_le ha.1
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    apply abs_le.mpr
    constructor <;> linarith
  have r : a ≤ hi q.1 := by
    apply le_min ha.2
    rw [le_sub_comm]
    apply abs_le.mpr
    constructor <;> linarith
  have ex : X (q.1,u) = a := by
    change max (lo q.1) (min (hi q.1) a) = a
    rw [min_eq_right r,max_eq_right l]
  have ey : Y (q.1,u) = b := by unfold Y; rw [ex]; dsimp; linarith
  have ez : Z (q.1,u) = c := by unfold Z; rw [ex]; dsimp; linarith
  have he := hm u
  unfold loss at he
  rw [ex,ey,ez] at he
  exact he

private theorem exists_trial (hc : CostContinuous C) (p : P) :
    ∃ v : U, ∀ u : U, loss C (p,v) ≤ loss C (p,u) := by
  have hn : (univ : Set U).Nonempty := ⟨⟨0,le_rfl,zero_le_one⟩,mem_univ _⟩
  have hh : Continuous (fun u : U => loss C (p,u)) :=
    (loss_cont hc).comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,_,hm⟩ := isCompact_univ.exists_isMinOn hn hh.continuousOn
  exact ⟨v,fun u => hm (mem_univ u)⟩

private theorem value (ho : Optimizes C R) (q : T)
    (hm : ∀ u : U, loss C q ≤ loss C (q.1,u)) :
    R q.1.val.1 q.1.val.2 = (Y q+Z q-2*X q)/3 := by
  have he := ho _ _ _ _ (valid q) (realizes q hm)
  rw [show V q-1/2 = q.1.val.1 by unfold V; ring,
      show Y q-Z q = q.1.val.2 by unfold Y Z; ring] at he
  exact he

theorem continuous (hc : CostContinuous C) (ho : Optimizes C R) :
    ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) Rectangle := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro s hs
  let G := {q : T | ∀ u : U, loss C q ≤ loss C (q.1,u)}
  have cg : IsClosed G := by
    unfold G
    rw [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le (loss_cont hc)
      ((loss_cont hc).comp (continuous_fst.prodMk continuous_const))
  let r := fun q : T => (Y q+Z q-2*X q)/3
  have cr : Continuous r := by
    have hx : Continuous X := by unfold X lo hi; fun_prop
    unfold r Y Z
    fun_prop
  have eq : Rectangle.domRestrict (fun p => R p.1 p.2) ⁻¹' s =
      Prod.fst '' (G ∩ r ⁻¹' s) := by
    ext p
    constructor
    · intro hp
      obtain ⟨v,hm⟩ := exists_trial hc p
      refine ⟨(p,v),⟨hm,?_⟩,rfl⟩
      change r (p,v) ∈ s
      rw [← show R p.val.1 p.val.2 = r (p,v) from value ho (p,v) hm]
      exact hp
    · rintro ⟨q,⟨hm,hr⟩,rfl⟩
      change R q.1.val.1 q.1.val.2 ∈ s
      rw [value ho q hm]
      exact hr
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (cg.inter (hs.preimage cr))

theorem attained (hc : CostContinuous C) (ho : Optimizes C R)
    {b j : ℝ} (hp : (b,j) ∈ Rectangle) :
    ∃ x y z, Feasible x y z (1/2+b) ∧ y-z = j ∧ Minimizes C x y z (1/2+b) ∧
      R b j = (y+z-2*x)/3 := by
  let p : P := ⟨(b,j),hp⟩
  obtain ⟨v,hm⟩ := exists_trial hc p
  let q : T := (p,v)
  refine ⟨X q,Y q,Z q,valid q,?_,realizes q hm,value ho q hm⟩
  unfold Y Z
  change (3/2-b-X q+j)/2 - (3/2-b-X q-j)/2 = j
  ring

theorem lift (hc : CostContinuous C) (ho : Optimizes C R)
    {b j : ℝ} (hp : (b,j) ∈ Rectangle) : 2*b/3+j-1 ≤ R b j := by
  obtain ⟨x,y,z,⟨_,_,hz,_,hs⟩,hj,_,hr⟩ := attained hc ho hp
  linarith [hz.1]

theorem endpoints {s₀ : ℝ} (hc : CostContinuous C) (ho : Optimizes C R)
    (hf : FacetFormula C s₀) (ha : Averaging C)
    (symm : ∀ a b c : ℝ, Feasible a b c (1/2) →
      C (1-a) (1-c) (1-b) (1/2) = C a b c (1/2)) : EndpointData R := by
  refine ⟨continuous hc ho,?_,?_⟩
  · intro j hj
    obtain ⟨x,y,z,h,_,hm,hr⟩ := attained hc ho
      (show ((0 : ℝ),j) ∈ Rectangle from ⟨by unfold J; norm_num,hj⟩)
    rw [add_zero] at h hm
    rw [hr]
    apply middle_zero symm h hm
    intro a b c habc hd ha'
    have e := ho _ _ _ _ habc ha'
    rw [hd,ho _ _ _ _ h hm] at e
    obtain ⟨_,_,_,_,hs⟩ := h
    obtain ⟨_,_,_,_,hs'⟩ := habc
    linarith
  · intro j hj
    obtain ⟨x,y,z,h,_,hm,hr⟩ := attained hc ho
      (show ((1/2 : ℝ),j) ∈ Rectangle from ⟨by unfold J; norm_num,hj⟩)
    rw [show (1/2 : ℝ)+1/2 = 1 by norm_num] at h hm
    rw [hr]
    exact saturated_nonneg hf ha h hm

end
end IceEntropy.ResponseLaw
