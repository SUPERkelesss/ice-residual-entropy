module

public import IceEntropy.FacetStrict
public import IceEntropy.ResponseLaw
import all IceEntropy.SquareCost

/-! A slice with t and y-z fixed has at most one minimizing triple.
Selection only uses slices which already have minimizers. -/

@[expose] public section
namespace IceEntropy.UniqueResponse
open FacetStrict FacetChoice SquareCost ResponseLaw Set
noncomputable section

variable {C : Cost} {x y z t X Y Z : ℝ}

theorem unique (h : Laws C) (hf : Feasible x y z t) (hg : Feasible X Y Z t)
    (hd : y-z = Y-Z) (hm : Minimizes C x y z t) (hn : Minimizes C X Y Z t) :
    x = X ∧ y = Y ∧ z = Z := by
  have sf := hf.2.2.2.2
  have sg := hg.2.2.2.2
  have resolve (he : x = X ∨ y = Y ∨ z = Z) : x = X ∧ y = Y ∧ z = Z := by
    rcases he with he|he|he <;> exact ⟨by linarith,by linarith,by linarith⟩
  by_contra ne
  have distinct : (x,y,z,t) ≠ (X,Y,Z,t) :=
    fun he => ne (resolve (.inl (congrArg Prod.fst he)))
  have edge : ¬ SameEdge x y z t X Y Z t := by
    rintro (⟨_,hy|hz⟩|⟨hx,_⟩|⟨hy,_⟩)
    · exact ne (resolve (.inr (.inl hy.1)))
    · exact ne (resolve (.inr (.inr hz.1)))
    · exact ne (resolve (.inl hx.1))
    · exact ne (resolve (.inr (.inl hy.1)))
  have mid {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      (a+b)/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  have fm : Feasible ((x+X)/2) ((y+Y)/2) ((z+Z)/2) t :=
    ⟨mid hf.1 hg.1,mid hf.2.1 hg.2.1,mid hf.2.2.1 hg.2.2.1,hf.2.2.2.1,by linarith⟩
  have hs := h.strict _ _ _ _ _ _ _ _ hf hg distinct edge
  rw [show (t+t)/2 = t by ring] at hs
  linarith only [hs,hm _ _ _ fm (by linarith),hn _ _ _ fm (by linarith)]

theorem exists_response (h : Laws C) : ∃ R : ℝ → ℝ → ℝ, Optimizes C R := by
  classical
  have select (b j : ℝ) : ∃ r : ℝ, ∀ x y z t, Feasible x y z t →
      Minimizes C x y z t → t-1/2 = b → y-z = j → r = (y+z-2*x)/3 := by
    by_cases he : ∃ x y z t, Feasible x y z t ∧ Minimizes C x y z t ∧
        t-1/2 = b ∧ y-z = j
    · obtain ⟨x,y,z,t,hf,hm,ht,hj⟩ := he
      refine ⟨(y+z-2*x)/3,?_⟩
      intro X Y Z T hg hn hT hJ
      have eq : T = t := by linarith
      subst T
      obtain ⟨rfl,rfl,rfl⟩ := unique h hf hg (hj.trans hJ.symm) hm hn
      rfl
    · exact ⟨0,fun x y z t hf hm ht hj => (he ⟨x,y,z,t,hf,hm,ht,hj⟩).elim⟩
  exact ⟨fun b j => (select b j).choose,fun x y z t hf hm =>
    (select _ _).choose_spec x y z t hf hm rfl rfl⟩

end
end IceEntropy.UniqueResponse
