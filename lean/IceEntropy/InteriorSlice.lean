module

public import IceEntropy.FacetStrict
public import IceEntropy.ResponseLaw
import all IceEntropy.SquareCost

/-! At fixed t and interior y-z the feasible slice contains a nontrivial
segment. Its midpoint costs strictly less than the global edge value. -/

@[expose] public section
namespace IceEntropy.InteriorSlice
open SquareCost FacetStrict FacetChoice Set
noncomputable section

def OnEdge (x y z t : ℝ) := SameEdge x y z t x y z t

variable {C : Cost} {S x y z t : ℝ}

theorem below (h : Laws C) (hu : ∀ x y z t, Feasible x y z t → C x y z t ≤ S)
    (hf : Feasible x y z t) (hm : Minimizes C x y z t) (hj : |y-z| < 1) :
    C x y z t < S := by
  let j := y-z
  let l := max 0 (|j|-t)
  let r := min 1 (2-t-|j|)
  let Y := fun s : ℝ => (2-t-s+j)/2
  let Z := fun s : ℝ => (2-t-s-j)/2
  obtain ⟨tl,tu⟩ := hf.2.2.2.1
  change |j| < 1 at hj
  have hlr : l < r := by
    unfold l r
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  have valid (s : ℝ) (hs : s ∈ Icc l r) : Feasible s (Y s) (Z s) t := by
    obtain ⟨s0, sl⟩ := max_le_iff.mp hs.1
    obtain ⟨s1, sr⟩ := le_min_iff.mp hs.2
    have jp := le_abs_self j
    have jn := neg_le_abs j
    unfold Y Z
    exact ⟨⟨s0,s1⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨tl,tu⟩,by ring⟩
  have fl := valid l (left_mem_Icc.mpr hlr.le)
  have fr := valid r (right_mem_Icc.mpr hlr.le)
  have ne : (l,Y l,Z l,t) ≠ (r,Y r,Z r,t) := fun h => hlr.ne (congrArg Prod.fst h)
  have ny : ¬ Shared (Y l) (Y r) := by
    rintro ⟨he,_⟩
    unfold Y at he
    linarith
  have nz : ¬ Shared (Z l) (Z r) := by
    rintro ⟨he,_⟩
    unfold Z at he
    linarith
  have off : ¬ SameEdge l (Y l) (Z l) t r (Y r) (Z r) t := by
    simp [SameEdge, ny, nz, show ¬ Shared l r from fun h => hlr.ne h.1]
  have lt := h.strict _ _ _ _ _ _ _ _ fl fr ne off
  rw [show (t+t)/2 = t by ring, show (Y l+Y r)/2 = Y ((l+r)/2) by unfold Y; ring,
    show (Z l+Z r)/2 = Z ((l+r)/2) by unfold Z; ring] at lt
  have fm := valid ((l+r)/2) ⟨by linarith,by linarith⟩
  have le := hm _ _ _ fm (by unfold Y Z j; ring)
  exact lt_of_le_of_lt le (lt.trans_le (by linarith only [hu _ _ _ _ fl, hu _ _ _ _ fr]))

theorem not_on_edge (h : Laws C) (hu : ∀ x y z t, Feasible x y z t → C x y z t ≤ S)
    (he : ∀ x y z t, Feasible x y z t → OnEdge x y z t → C x y z t = S)
    (hf : Feasible x y z t) (hm : Minimizes C x y z t) (hj : |y-z| < 1) :
    ¬ OnEdge x y z t :=
  fun ho => (below h hu hf hm hj).ne (he _ _ _ _ hf ho)

end
end IceEntropy.InteriorSlice
