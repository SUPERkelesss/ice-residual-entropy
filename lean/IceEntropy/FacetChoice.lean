module

public import IceEntropy.Lobachevsky
public import IceEntropy.SquareCost
import all IceEntropy.SquareCost

/-! From the explicit saturated entropy to the physical slice at fixed
fourth coordinate and fixed y-z. Once a minimizer is supplied no global
continuity hypothesis is needed. -/

@[expose] public section
namespace IceEntropy.FacetChoice
open SquareCost Lobachevsky Set
noncomputable section

def Minimizes (C : Cost) (x y z t : ℝ) : Prop :=
  ∀ a b c : ℝ, Feasible a b c t → b-c = y-z → C x y z t ≤ C a b c t

def FacetFormula (C : Cost) (s₀ : ℝ) : Prop :=
  ∀ x y z : ℝ, Feasible x y z 1 → C x y z 1 = s₀ - (f x + f y + f z)

variable {C : Cost} {x y z t s₀ : ℝ}

theorem saturated_pos (hf : FacetFormula C s₀) (h : Feasible x y z 1)
    (hm : Minimizes C x y z 1) (hne : y ≠ z) : 0 < (y+z-2*x)/3 := by
  have eq := hf x y z h
  obtain ⟨hx,hy,hz,_,hs⟩ := h
  apply Lobachevsky.transverse_pos (by linarith) hx.1 hy.1 hz.1 (sub_ne_zero.mpr hne)
  intro a b c ha hb hc habc hj
  have had : Feasible a b c 1 :=
    ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩, ⟨zero_le_one, le_rfl⟩,
      by linarith⟩
  have he := hm a b c had hj
  rw [eq, hf a b c had] at he
  linarith

/-- At zero transverse difference the two averaging steps preserve
the slice after cyclic relabeling. This holds for every t. -/
theorem diagonal_zero (ha : Averaging C) (h : Feasible x y y t)
    (hm : Minimizes C x y y t) : (y+y-2*x)/3 = 0 := by
  obtain ⟨⟨xl,xu⟩,_,_,⟨tl,tu⟩,hs⟩ := h
  by_contra hn
  have hb : t-1/2 ∈ J := by constructor <;> linarith
  have hw : 1/2-x ∈ J := by constructor <;> linarith
  obtain ⟨v,hv,lt⟩ := descent ha hb hw (fun e => hn (by linarith))
  have hvf := feasible hb hv
  unfold D at lt
  rw [show 1/2 + (t-1/2) = t by ring] at hvf lt
  rw [show 1/2 - (1/2-x) = x by ring,
      show 1/2 + (1/2-x-(t-1/2))/2 = y by linarith] at lt
  exact lt.not_ge (hm _ _ _ hvf (by ring))

theorem saturated_nonneg (hf : FacetFormula C s₀) (ha : Averaging C)
    (h : Feasible x y z 1) (hm : Minimizes C x y z 1) : 0 ≤ (y+z-2*x)/3 := by
  by_cases he : y = z
  · subst z
    exact (diagonal_zero ha h hm).ge
  exact (saturated_pos hf h hm he).le

/-- Complement followed by swapping the middle two coordinates preserves
the slice at t = 1/2. Uniqueness is only required for the first coordinate. -/
theorem middle_zero
    (symm : ∀ a b c : ℝ, Feasible a b c (1/2) →
      C (1-a) (1-c) (1-b) (1/2) = C a b c (1/2))
    (h : Feasible x y z (1/2)) (hm : Minimizes C x y z (1/2))
    (uniq : ∀ a b c : ℝ, Feasible a b c (1/2) → b-c = y-z →
      Minimizes C a b c (1/2) → a = x) :
    (y+z-2*x)/3 = 0 := by
  have eq := symm x y z h
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,⟨zl,zu⟩,ht,hs⟩ := h
  have h' : Feasible (1-x) (1-z) (1-y) (1/2) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ht, by linarith⟩
  have hj : 1-z-(1-y) = y-z := by ring
  have he : 1-x = x := by
    apply uniq _ _ _ h' hj
    intro a b c habc hd
    rw [eq]
    exact hm a b c habc (hd.trans hj)
  linarith

end
end IceEntropy.FacetChoice
