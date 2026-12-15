module

public import IceEntropy.SquareCost
public import IceEntropy.AngularDomination
import all IceEntropy.SquareCost

/-! Convexity of the equal-middle-coordinate slice. No nontrivial
segment in this slice lies on an edge of the feasible polytope. -/

@[expose] public section
namespace IceEntropy.FacetStrict
open Set SquareCost
open AngularDomination (rect)
noncomputable section

def Shared (x X : ℝ) : Prop := x = X ∧ (x = 0 ∨ x = 1)

/-- Two distinct coordinate positions each fixed to an extreme value.
The extreme values for the two positions may differ. -/
def SameEdge (x y z t X Y Z T : ℝ) : Prop :=
  ((Shared x X ∨ Shared t T) ∧ (Shared y Y ∨ Shared z Z)) ∨
    (Shared x X ∧ Shared t T) ∨ (Shared y Y ∧ Shared z Z)

structure Laws (C : Cost) : Prop where
  convex : ∀ x y z t X Y Z T, Feasible x y z t → Feasible X Y Z T →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      C (a*x+b*X) (a*y+b*Y) (a*z+b*Z) (a*t+b*T) ≤ a*C x y z t + b*C X Y Z T
  strict : ∀ x y z t X Y Z T, Feasible x y z t → Feasible X Y Z T →
    (x,y,z,t) ≠ (X,Y,Z,T) → ¬ SameEdge x y z t X Y Z T →
      C ((x+X)/2) ((y+Y)/2) ((z+Z)/2) ((t+T)/2) < (C x y z t + C X Y Z T)/2
  swap : ∀ x y z t, Feasible x y z t → C x y z t = C y x z t
  cycle : ∀ x y z t, Feasible x y z t → C x y z t = C z x y t

variable {C : Cost}

theorem averaging (h : Laws C) : Averaging C := by
  constructor
  intro x y z t hf
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,hz,ht,hs⟩ := hf
  have f : Feasible x y z t := ⟨⟨xl,xu⟩,⟨yl,yu⟩,hz,ht,hs⟩
  have g : Feasible y x z t := ⟨⟨yl,yu⟩,⟨xl,xu⟩,hz,ht,by linarith⟩
  have mid : (x+y)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have m : Feasible ((x+y)/2) ((x+y)/2) z t := ⟨mid,mid,hz,ht,by linarith⟩
  rw [← h.cycle _ _ _ _ m]
  constructor
  · have hc := h.convex _ _ _ _ _ _ _ _ f g (1/2) (1/2) (by norm_num)
      (by norm_num) (by norm_num)
    rw [show 1/2*x+1/2*y = (x+y)/2 by ring,show 1/2*y+1/2*x = (x+y)/2 by ring,
      show 1/2*z+1/2*z = z by ring,show 1/2*t+1/2*t = t by ring,← h.swap _ _ _ _ f] at hc
    linarith
  · intro hn hi
    have ne : (x,y,z,t) ≠ (y,x,z,t) := fun he => hn (congrArg Prod.fst he)
    have notedge : ¬ SameEdge x y z t y x z t := by
      have hz' : ¬ Shared z z := by
        rintro ⟨_,h₀|h₁⟩ <;> linarith [hi.1,hi.2]
      simp [SameEdge,hz',show ¬ Shared x y from fun h => hn h.1,
        show ¬ Shared y x from fun h => hn h.1.symm]
    have hc := h.strict _ _ _ _ _ _ _ _ f g ne notedge
    rw [add_comm y x,show (z+z)/2 = z by ring,show (t+t)/2 = t by ring,
      ← h.swap _ _ _ _ f] at hc
    linarith

theorem feasible_D {p : ℝ × ℝ} (hp : p ∈ rect (1/2) (1/2)) :
    Feasible (1/2-p.2) (1/2+(p.2-p.1)/2) (1/2+(p.2-p.1)/2) (1/2+p.1) :=
  feasible (abs_le.mp hp.1) (abs_le.mp hp.2)

theorem convex_D (h : Laws C) :
    ConvexOn ℝ (rect (1/2) (1/2)) (fun p => D C p.1 p.2) := by
  constructor
  · have he : rect (1/2) (1/2) = J ×ˢ J := by
      ext p
      exact and_congr abs_le abs_le
    rw [he]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  intro p hp q hq a b ha hb hab
  have hc := h.convex _ _ _ _ _ _ _ _ (feasible_D hp) (feasible_D hq) a b ha hb hab
  simp only [D,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show 1/2-(a*p.2+b*q.2) = a*(1/2-p.2)+b*(1/2-q.2) by linarith,
    show 1/2+(a*p.2+b*q.2-(a*p.1+b*q.1))/2 =
      a*(1/2+(p.2-p.1)/2)+b*(1/2+(q.2-q.1)/2) by linarith,
    show 1/2+(a*p.1+b*q.1) = a*(1/2+p.1)+b*(1/2+q.1) by linarith]
  exact hc

theorem strict_D (h : Laws C) {p q : ℝ × ℝ} (hp : p ∈ rect (1/2) (1/2))
    (hq : q ∈ rect (1/2) (1/2)) (hne : p ≠ q) :
    D C ((p.1+q.1)/2) ((p.2+q.2)/2) < (D C p.1 p.2 + D C q.1 q.2)/2 := by
  let m := fun x : ℝ × ℝ => 1/2 + (x.2-x.1)/2
  have ne : (1/2-p.2,m p,m p,1/2+p.1) ≠ (1/2-q.2,m q,m q,1/2+q.1) := by
    intro he
    simp only [Prod.mk.injEq] at he
    exact hne (Prod.ext (by linarith [he.2.2.2]) (by linarith [he.1]))
  have nmid : ¬ Shared (m p) (m q) := by
    obtain ⟨pl,pu⟩ := abs_le.mp hp.1
    obtain ⟨rl,ru⟩ := abs_le.mp hp.2
    obtain ⟨ql,qu⟩ := abs_le.mp hq.1
    obtain ⟨sl,su⟩ := abs_le.mp hq.2
    unfold Shared m
    rintro ⟨he,h₀|h₁⟩ <;> apply hne <;> ext <;> linarith
  have notedge : ¬ SameEdge (1/2-p.2) (m p) (m p) (1/2+p.1)
      (1/2-q.2) (m q) (m q) (1/2+q.1) := by
    simp only [SameEdge,nmid,or_self,and_false,false_or,or_false]
    rintro ⟨⟨hx,_⟩,⟨ht,_⟩⟩
    exact hne (Prod.ext (by linarith) (by linarith))
  have hc := h.strict _ _ _ _ _ _ _ _ (feasible_D hp) (feasible_D hq) ne notedge
  unfold D
  rw [show 1/2-(p.2+q.2)/2 = (1/2-p.2+(1/2-q.2))/2 by ring,
    show 1/2+((p.2+q.2)/2-(p.1+q.1)/2)/2 =
      (1/2+(p.2-p.1)/2+(1/2+(q.2-q.1)/2))/2 by ring,
    show 1/2+(p.1+q.1)/2 = (1/2+p.1+(1/2+q.1))/2 by ring]
  exact hc

end
end IceEntropy.FacetStrict
