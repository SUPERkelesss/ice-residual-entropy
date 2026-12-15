module

public import IceEntropy.AngularDomination
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mixed square cost in PC §1. A compact trial interval and a
continuous clipping operation handle the collapsed fibers at q = ±1/2.
The choice of extension outside the square has no variational meaning. -/

@[expose] public section
namespace IceEntropy.MixedSquare
open AngularDomination Set
noncomputable section

abbrev Point := ℝ × ℝ
abbrev square := rect (1/2) (1/2)

def Strict (D : Point → ℝ) : Prop :=
  ∀ x ∈ square, ∀ y ∈ square, x ≠ y →
    D ((x.1+y.1)/2,(x.2+y.2)/2) < (D x + D y)/2

def Feasible (x : Point) (v : ℝ) : Prop :=
  |v+x.2| ≤ 1/2 ∧ |v-x.2| ≤ 1/2

def energy (D : Point → ℝ) (x : Point) (v : ℝ) :=
  (D (x.1,v+x.2) + D (x.1,v-x.2))/2

def Optimal (D M : Point → ℝ) : Prop :=
  ∀ x ∈ square, (∃ v, Feasible x v ∧ M x = energy D x v) ∧
    ∀ t, Feasible x t → M x ≤ energy D x t

variable {D M : Point → ℝ}

private abbrev U := ↥(Icc (-(1/2) : ℝ) (1/2))

private def clip (x : Point) (t : U) :=
  max (|x.2|-1/2) (min (1/2-|x.2|) t.val)

private theorem clipped {x : Point} (hx : x ∈ square) (t : U) : Feasible x (clip x t) := by
  have hq : |x.2| ≤ 1/2 := hx.2
  have l : |x.2|-1/2 ≤ clip x t := le_max_left _ _
  have r : clip x t ≤ 1/2-|x.2| := max_le (by linarith) (min_le_left _ _)
  have h₁ := le_abs_self x.2
  have h₂ := neg_le_abs x.2
  unfold Feasible
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem covered {x : Point} {v : ℝ} (hv : Feasible x v) :
    ∃ t : U, clip x t = v := by
  obtain ⟨a,b⟩ := abs_le.mp hv.1
  obtain ⟨c,d⟩ := abs_le.mp hv.2
  have lo : |x.2| - 1/2 ≤ v := sub_le_iff_le_add.mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hi : v ≤ 1/2 - |x.2| := le_sub_comm.mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨⟨v,by constructor <;> linarith⟩,?_⟩
  change max _ (min _ v) = v
  rw [min_eq_right hi,max_eq_right lo]

theorem continuous_min (hd : Continuous D) :
    ∃ M, Continuous M ∧ Optimal D M := by
  let F : Point × U → ℝ := fun p => energy D p.1 (clip p.1 p.2)
  have cf : Continuous F := by unfold F energy clip; fun_prop
  have ex (x : Point) : ∃ t : U, ∀ y, F (x,t) ≤ F (x,y) := by
    have hn : (univ : Set U).Nonempty := ⟨⟨0,by norm_num⟩,mem_univ _⟩
    have c : Continuous (fun t : U => F (x,t)) :=
      cf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn hn c.continuousOn
    exact ⟨t,fun y => ht (mem_univ y)⟩
  choose t ht using ex
  let M := fun x => F (x,t x)
  refine ⟨M,?_,?_⟩
  · rw [continuous_iff_isClosed]
    intro S hs
    let G := {p : Point × U | ∀ y, F p ≤ F (p.1,y)}
    have cg : IsClosed G := by
      unfold G
      rw [ofPred_forall]
      exact isClosed_iInter fun y => isClosed_le cf
        (cf.comp (continuous_fst.prodMk continuous_const))
    have eq : M ⁻¹' S = Prod.fst '' (G ∩ F ⁻¹' S) := by
      ext x
      constructor
      · exact fun hx => ⟨(x,t x),⟨ht x,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hm,hS⟩,rfl⟩
        change F (x,t x) ∈ S
        rw [le_antisymm (ht x y) (hm (t x))]
        exact hS
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (cg.inter (hs.preimage cf))
  · intro x hx
    refine ⟨⟨_,clipped hx (t x),rfl⟩,?_⟩
    intro v hv
    obtain ⟨y,rfl⟩ := covered hv
    exact ht x y

private theorem pair {x : Point} {v : ℝ} (hx : x ∈ square) (hv : Feasible x v) :
    (x.1,v+x.2) ∈ square ∧ (x.1,v-x.2) ∈ square :=
  ⟨⟨hx.1,hv.1⟩,⟨hx.1,hv.2⟩⟩

theorem convex (hd : ConvexOn ℝ square D) (hm : Optimal D M) :
    ConvexOn ℝ square M := by
  refine ⟨hd.1,?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨v,hv,ex⟩ := (hm x hx).1
  obtain ⟨w,hw,ey⟩ := (hm y hy).1
  obtain ⟨xp,xm⟩ := pair hx hv
  obtain ⟨yp,ym⟩ := pair hy hw
  have ep : ((a • x + b • y).1,a*v+b*w+(a • x + b • y).2) =
      a • (x.1,v+x.2) + b • (y.1,w+y.2) := by
    ext <;> simp
    ring
  have em : ((a • x + b • y).1,a*v+b*w-(a • x + b • y).2) =
      a • (x.1,v-x.2) + b • (y.1,w-y.2) := by
    ext <;> simp
    ring
  have mp := hd.1 xp yp ha hb hab
  have mm := hd.1 xm ym ha hb hab
  rw [← ep] at mp
  rw [← em] at mm
  apply ((hm _ (hd.1 hx hy ha hb hab)).2 (a*v+b*w) ⟨mp.2,mm.2⟩).trans
  rw [ex,ey]
  unfold energy
  rw [ep,em]
  have lp := hd.2 xp yp ha hb hab
  have lm := hd.2 xm ym ha hb hab
  simp only [smul_eq_mul] at lp lm ⊢
  linarith only [lp,lm]

private def mid (x y : Point) : Point := ((x.1+y.1)/2,(x.2+y.2)/2)

private theorem mid_mem (hd : ConvexOn ℝ square D)
    {x y : Point} (hx : x ∈ square) (hy : y ∈ square) : mid x y ∈ square := by
  have eq : mid x y = (1/2 : ℝ) • x + (1/2 : ℝ) • y := by
    ext <;> simp [mid] <;> ring
  rw [eq]
  exact hd.1 hx hy (by norm_num) (by norm_num) (by norm_num)

private theorem mid_le (st : Strict D) {x y : Point} (hx : x ∈ square)
    (hy : y ∈ square) : D (mid x y) ≤ (D x+D y)/2 := by
  by_cases h : x = y
  · subst y
    rw [show mid x x = x by ext <;> simp [mid]]
    exact le_of_eq (by ring)
  exact (st x hx y hy h).le

theorem strict (hd : ConvexOn ℝ square D) (st : Strict D) (hm : Optimal D M) :
    Strict M := by
  intro x hx y hy hne
  obtain ⟨v,hv,ex⟩ := (hm x hx).1
  obtain ⟨w,hw,ey⟩ := (hm y hy).1
  obtain ⟨xp,xm⟩ := pair hx hv
  obtain ⟨yp,ym⟩ := pair hy hw
  have ep : ((mid x y).1,(v+w)/2+(mid x y).2) = mid (x.1,v+x.2) (y.1,w+y.2) := by
    unfold mid
    simp only
    congr 1
    ring
  have em : ((mid x y).1,(v+w)/2-(mid x y).2) = mid (x.1,v-x.2) (y.1,w-y.2) := by
    unfold mid
    simp only
    congr 1
    ring
  have mp := mid_mem hd xp yp
  have mm := mid_mem hd xm ym
  rw [← ep] at mp
  rw [← em] at mm
  apply lt_of_le_of_lt ((hm _ (mid_mem hd hx hy)).2 ((v+w)/2) ⟨mp.2,mm.2⟩)
  rw [ex,ey]
  unfold energy
  rw [ep,em]
  have alt : (x.1,v+x.2) ≠ (y.1,w+y.2) ∨ (x.1,v-x.2) ≠ (y.1,w-y.2) := by
    by_contra! eq
    simp only [Prod.mk.injEq] at eq
    exact hne (Prod.ext eq.1.1 (by linarith [eq.1.2,eq.2.2]))
  rcases alt with hp|hm'
  · have h : D (mid _ _) < _ := st _ xp _ yp hp
    linarith only [h,mid_le st xm ym]
  · have h : D (mid _ _) < _ := st _ xm _ ym hm'
    linarith only [h,mid_le st xp yp]

theorem exists_mixed (hc : Continuous D) (hd : ConvexOn ℝ square D) (st : Strict D) :
    ∃ M : Point → ℝ, Continuous M ∧ Optimal D M ∧ Strict M ∧ ConvexOn ℝ square M := by
  obtain ⟨M,c,m⟩ := continuous_min hc
  exact ⟨M,c,m,strict hd st m,convex hd m⟩

end
end IceEntropy.MixedSquare
