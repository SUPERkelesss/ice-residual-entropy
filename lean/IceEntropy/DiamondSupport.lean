module

public import IceEntropy.DiamondMinimum
public import IceEntropy.PlaneSupport
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all IceEntropy.SquareCost

/-! Supporting slopes for the tilted minimum in TR (1). The choice can
be made measurable in the mean for each fixed force. All choices satisfy
the same bound on compact subintervals. -/

@[expose] public section
namespace IceEntropy.DiamondBackground
open Set SquareCost
open PairGraph (diamondCost diamond_bulk)
noncomputable section
variable {b g ξ u : ℝ}

theorem m_convex (g : ℝ) : ConvexOn ℝ J (fun b => m b g) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy s t hs ht one
  have hb := (convex_Icc (-(1/2:ℝ)) (1/2)) hx hy hs ht one
  have w := (convex_Icc (-(1/2:ℝ)) (1/2)) (selected hx g).1 (selected hy g).1 hs ht one
  have l := (selected hb g).2 _ w
  have v := (FacetStrict.convex_D diamond_bulk.convex).2
    (show (x,select x g) ∈ MixedSquare.square from
      ⟨abs_le.mpr hx,abs_le.mpr (selected hx g).1⟩)
    (show (y,select y g) ∈ MixedSquare.square from
      ⟨abs_le.mpr hy,abs_le.mpr (selected hy g).1⟩) hs ht one
  refine l.trans ?_
  simp only [m,objective,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at v ⊢
  linarith only [v]

def Supports (b g ξ : ℝ) : Prop := ∀ y ∈ J, m b g + ξ*(y-b) ≤ m y g

theorem support_exists (hb : |b| < 1/2) (g : ℝ) : ∃ ξ, Supports b g ξ :=
  PlaneClass.scalar_support (m_convex g) (abs_lt.mp hb)

theorem support_bound (hu : u < 1/2) :
    ∃ K : ℝ, ∀ b g ξ, |b| ≤ u → |g| ≤ 1 → Supports b g ξ → |ξ| ≤ K := by
  let d := 1/2-u
  have hd : 0 < d := sub_pos.mpr hu
  have t : IsCompact (J ×ˢ Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := t.exists_bound_of_continuousOn
    (m_continuous.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  refine ⟨2*L/d,?_⟩
  intro b g ξ hb hg h
  have bound (y : ℝ) (hy : y ∈ J) : -L ≤ m y g ∧ m y g ≤ L :=
    abs_le.mp (by simpa [Real.norm_eq_abs] using hL (y,g) ⟨hy,abs_le.mp hg⟩)
  have lo := (bound b (abs_le.mp (hb.trans hu.le))).1
  obtain ⟨l,r⟩ := abs_le.mp hb
  have hm : b-d ∈ J := by unfold d; constructor <;> linarith
  have hp : b+d ∈ J := by unfold d; constructor <;> linarith
  rw [le_div_iff₀ hd,← show |ξ*d| = |ξ| * d by rw [abs_mul,abs_of_pos hd],abs_le]
  constructor
  · linarith only [lo,h _ hm,(bound _ hm).2]
  · linarith only [lo,h _ hp,(bound _ hp).2]

theorem measurable_support (hu : 0 ≤ u) (hu' : u < 1/2) (g : ℝ) :
    ∃ c : ℝ → ℝ, Monotone c ∧ Measurable c ∧ ∀ b, |b| ≤ u → Supports b g (c b) := by
  classical
  let clip := fun x : ℝ => max (-u) (min u x)
  have in_range (x) : |clip x| ≤ u :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let s := fun x : ℝ => if h : |x| < 1/2 then (support_exists h g).choose else 0
  have h (x) : Supports (clip x) g (s (clip x)) := by
    have hx := (in_range x).trans_lt hu'
    simp only [s,dite_eq_left hx]
    exact (support_exists hx g).choose_spec
  have mono : Monotone (s ∘ clip) := by
    intro x y hxy
    have le : clip x ≤ clip y := max_le_max le_rfl (min_le_min le_rfl hxy)
    simp only [Function.comp_apply]
    rcases le.eq_or_lt with e | lt
    · rw [e]
    have mem (z) : clip z ∈ J := abs_le.mp ((in_range z).trans hu'.le)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
    linarith only [h x _ (mem y),h y _ (mem x)]
  refine ⟨s ∘ clip,mono,mono.measurable,?_⟩
  intro b hb
  have fix : clip b = b := by
    rw [show clip b = max (-u) (min u b) from rfl,min_eq_right (abs_le.mp hb).2,
      max_eq_right (abs_le.mp hb).1]
  simpa only [Function.comp_apply,fix] using h b

end
end IceEntropy.DiamondBackground
