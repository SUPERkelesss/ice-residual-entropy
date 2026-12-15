module

public import IceEntropy.StepProblem
public import IceEntropy.PlaneExtend
import IceEntropy.PlanePaste

public section
namespace IceEntropy.StepProblem
open Set LogGeometry PlaneClass

theorem extend_pin {a : ℝ} {U : P → ℝ} (h : Pinned a U) :
    ∃ V, BoundedSlope V ∧ Period 1 0 V ∧
      (∀ x z, V (x+1/2,z) = -V (x,z)) ∧
      ∀ x ∈ Icc (-1/4 : ℝ) (1/4), ∀ z, V (x,z) = U (x,z) := by
  let W := fun p : P => -U (p.1-1/2,p.2)
  have hw : BoundedSlope W := by
    constructor
    · intro x y z
      simp only [W, neg_sub_neg, abs_sub_comm (U (y-1/2,z))]
      simpa only [sub_sub_sub_cancel_right] using h.lip.x (x-1/2) (y-1/2) z
    · intro x z t
      simp only [W, neg_sub_neg, abs_sub_comm (U (x-1/2,t))]
      exact h.lip.z _ _ _
  let D := {p : P | p.1 ≤ 1/4}
  have side (z : ℝ) : W (1/4,z) = U (1/4,z) := by
    dsimp only [W]
    rw [show (1:ℝ)/4-1/2 = -1/4 by ring, (h.sides z).1,(h.sides z).2,neg_zero]
  have he : EqOn W U (frontier D) := by
    rintro ⟨x,z⟩ hp
    rw [frontier_eq_closure_inter_closure] at hp
    have lo : x ≤ 1/4 := (isClosed_le continuous_fst continuous_const).closure_subset_iff.mpr
      (Subset.rfl : D ⊆ D) hp.1
    have hi : 1/4 ≤ x := closure_minimal (s := Dᶜ) (t := {p : P | 1/4 ≤ p.1})
      (fun p hq => (lt_of_not_ge (show ¬p.1 ≤ 1/4 from hq)).le)
      (isClosed_le continuous_const continuous_fst) hp.2
    rw [le_antisymm lo hi]
    exact side z
  let G := glue D W U
  have hg : BoundedSlope G := hw.glue h.lip he
  have left (x z : ℝ) (hx : x ≤ 1/4) : G (x,z) = U (x,z) :=
    glue_of_mem (show (x,z) ∈ D from hx)
  have right (x z : ℝ) (hx : 1/4 ≤ x) : G (x,z) = -U (x-1/2,z) := by
    rcases hx.eq_or_lt with e | e
    · subst x
      exact (left _ _ le_rfl).trans (side z).symm
    · exact glue_of_notMem (show (x,z) ∉ D from e.not_ge)
  have endpts (z : ℝ) : G (-1/4+1,z) = G (-1/4,z) + 0 := by
    rw [right _ _ (by norm_num),left _ _ (by norm_num),
      show (-1:ℝ)/4+1-1/2 = 1/4 by ring, (h.sides z).1,(h.sides z).2, neg_zero,add_zero]
  obtain ⟨V,hv,hp,hg'⟩ := exists_periodic (l := -1/4) (d := 0) (w := 1)
    (by norm_num) G (fun x _ y _ z => hg.x x y z) (fun x _ z t => hg.z x z t) endpts
  have base (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4)) (z : ℝ) : V (x,z) = U (x,z) :=
    (hg' x ⟨hx.1,by linarith [hx.2]⟩ z).trans (left _ _ hx.2)
  refine ⟨V,hv,hp,?_,base⟩
  have half (x : ℝ) (hx : x ∈ Icc (-1/4 : ℝ) (1/4)) (z : ℝ) :
      V (x+1/2,z) = -V (x,z) := by
    rw [hg' _ ⟨by linarith [hx.1],by linarith [hx.2]⟩ z, right _ _ (by linarith [hx.1]),
      add_sub_cancel_right,base x hx]
  let A := fun p : P => V (p.1+1/2,p.2)
  let B := fun p : P => -V p
  have pa : Period 1 0 A := by
    intro x z
    dsimp only [A]
    rw [show x+1+1/2 = x+1/2+1 by ring,hp]
  have pb : Period 1 0 B := by
    intro x z
    dsimp only [B]
    rw [hp,add_zero,add_zero]
  have eq : A = B := by
    apply pa.eq_of_Ico pb (l := -1/4) (by norm_num)
    intro x hx z
    dsimp only [A,B]
    rcases le_or_gt x (1/4) with e | e
    · exact half x ⟨hx.1,e⟩ z
    have g := half (x-1/2) ⟨by linarith,by linarith [hx.2]⟩ z
    rw [sub_add_cancel] at g
    rw [show x+1/2 = x-1/2+1 by ring,hp,g,neg_neg,add_zero]
  exact fun x z => congrFun eq (x,z)

end IceEntropy.StepProblem
