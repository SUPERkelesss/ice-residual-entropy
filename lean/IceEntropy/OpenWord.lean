module

public import IceEntropy.OpenSheets
public import IceEntropy.OpenAction
public import IceEntropy.WordCycle
public import IceEntropy.WordBasis

/-! Exact equality between the open transfer-matrix contraction of a
nonempty word and the count on the partially wired port graph. -/

@[expose] public section
namespace IceEntropy.OpenSheets
open Finset Layers OpenRouting FourierVertex ColorVertex IceWord CutTransfer
open TracePaths (transfer)
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

def sheets (d : Fin (n+1) → Offsets Q) (x : Walk n Q) : ℝ :=
  ∏ i, localWeight ice (d i) (bottom x i) (top x i) (x.2.2.2 i)

omit [DecidableEq Q] in
private theorem legal_factor (d : Fin (n+1) → Offsets Q) (x : Walk n Q) :
    sheets d x = if Balanced (make d x) then 1 else 0 := by
  have check : ∀ z : Ports, (univ.filter fun i => z i).card = 2 ↔ PairGraph.total z = 2 := by
    decide +kernel
  have eq : sheets d x = ∏ a : Site n Q × Bool, ice (make d x a) := by
    simp only [sheets,localWeight,ClosedIce.weight,Fintype.prod_prod_type,Fintype.prod_bool,
      make, Bool.false_eq_true,ite_true,ite_false,prod_mul_distrib]
  rw [eq]
  simp only [ice,check,Fintype.prod_ite_zero,prod_const_one,OpenRouting.Balanced]
  congr 1

theorem walk_count (d : Fin (n+1) → Offsets Q) (T : Finset Q) (f : Mask Q → Mask Q → ℝ) :
    OpenRouting.count (graph d) (wired n T) (fun z => f (first z) (last z)) =
      ∑ x : Walk n Q, if ∀ p ∉ T, x.1 p = x.2.1 p then
        sheets d x * f x.1 x.2.1 else 0 := by
  let h := fun x : Walk n Q => Legal (graph d) (wired n T) (make d x)
  have eq (x : Walk n Q) :
      (if ∀ p ∉ T, x.1 p = x.2.1 p then sheets d x * f x.1 x.2.1 else 0) =
        if h x then f x.1 x.2.1 else 0 := by
    rw [legal_factor]
    have iff : h x ↔ OpenRouting.Balanced (make d x) ∧ ∀ p ∉ T, x.1 p = x.2.1 p :=
      and_congr_right fun _ => makes _ _ _
    split_ifs <;> first | rfl | exact one_mul _ | exact zero_mul _ | tauto
  simp_rw [eq]
  rw [← sum_filter,OpenRouting.count]
  refine sum_bij (fun z _ => parse z.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,by unfold h; rw [make_parse]; exact z.property⟩
  · intro z _ y _ he
    apply Subtype.ext
    exact (make_parse d z).symm.trans ((congrArg (make d) he).trans (make_parse d y))
  intro x hx
  exact ⟨⟨make d x,(mem_filter.mp hx).2⟩,mem_univ _,parse_make _ _⟩

def order (q : Offsets Q) (b : Bool) (v : List Bool) (i : Fin (v.length+1)) : Offsets Q :=
  if (b::v).get i then q else reverse q

theorem sheet (q : Offsets Q) (b : Bool) (v : List Bool) (i : Fin (v.length+1)) :
    transfer (localWeight ice (order q b v i)) =
      WordCycle.entry (WordBasis.arrow q) ((b::v).get i) := by
  unfold order WordCycle.entry WordBasis.arrow
  split
  · rfl
  exact reversed ice q

theorem path_product (q : Offsets Q) (b : Bool) (v : List Bool)
    (x y : Mask Q) (u : Fin v.length → Mask Q) :
    ∑ a : Fin (v.length+1) → Labels Q, sheets (order q b v) (x,y,u,a) =
      WordCycle.path (WordBasis.arrow q) b v x y u := by
  let l : Fin (v.length+1) → Mask Q := Fin.cons x u
  let r : Fin (v.length+1) → Mask Q := Fin.snoc u y
  have e : ∑ a : Fin (v.length+1) → Labels Q, sheets (order q b v) (x,y,u,a) =
      ∏ i, transfer (localWeight ice (order q b v i)) (l i) (r i) := by
    exact (Fintype.prod_sum (fun i => localWeight ice (order q b v i) (l i) (r i))).symm
  rw [e]
  simp_rw [sheet]
  rw [Fin.prod_univ_castSucc]
  simp only [WordCycle.path,l,r,Fin.snoc_castSucc,Fin.snoc_last]

theorem contraction (q : Offsets Q) (b : Bool) (v : List Bool)
    (T : Finset Q) (f : Mask Q → Mask Q → ℝ) :
    openSum (wordMat (WordBasis.arrow q) (b::v)) T f =
      OpenRouting.count (graph (order q b v)) (wired v.length T)
        (fun z => f (first z) (last z)) := by
  rw [walk_count,openSum]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : ∀ p ∉ T, x p = y p
  · simp only [ite_eq_left h,← sum_mul,WordCycle.word_apply,path_product]
  simp [h]

end
end IceEntropy.OpenSheets
