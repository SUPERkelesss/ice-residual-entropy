module

public import IceEntropy.GibbsBulk
import all IceEntropy.SquareCost

/-! The background in TR §2. In positive coordinates set w = 1/2 - a₀.
On the symmetric slice j = 0 the transverse current is w - b/3.
Negating g gives the negative-layer problem after undoing the sign flip. -/

@[expose] public section
namespace IceEntropy.DiamondBackground
open Set Filter Topology SquareCost FacetStrict
open PairGraph (diamondCost diamond_bulk)
noncomputable section
variable {b g w : ℝ}

def objective (b g w : ℝ) := D diamondCost b w - g*(w-b/3)

private theorem continuous_D {X : Type*} [TopologicalSpace X] {B W : X → ℝ}
    (cb : Continuous B) (cw : Continuous W) (hb : ∀ p, B p ∈ J) (hw : ∀ p, W p ∈ J) :
    Continuous (fun p => D diamondCost (B p) (W p)) := by
  obtain ⟨L,c,e⟩ := DerivedDensities.square_extension diamond_bulk
  apply (c.comp (cb.prodMk cw)).congr
  exact fun p => e (show (B p,W p) ∈ MixedSquare.square from
    ⟨abs_le.mpr (hb p),abs_le.mpr (hw p)⟩)

theorem minimum (hb : b ∈ J) (g : ℝ) :
    ∃ w ∈ J, ∀ v ∈ J, objective b g w ≤ objective b g v := by
  have c : ContinuousOn (objective b g) J := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_D continuous_const continuous_subtype_val (fun _ => hb)
      (fun p => p.property)).sub (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  obtain ⟨w,hw,h⟩ := isCompact_Icc.exists_isMinOn ⟨b,hb⟩ c
  exact ⟨w,hw,fun _ hv => h hv⟩

open scoped Classical in
def select (b g : ℝ) := if hb : b ∈ J then (minimum hb g).choose else 0

def rho (b g : ℝ) := select b g - b/3

def m (b g : ℝ) := objective b g (select b g)

theorem selected (hb : b ∈ J) (g : ℝ) :
    select b g ∈ J ∧ ∀ v ∈ J, m b g ≤ objective b g v := by
  unfold m select
  rw [dite_eq_left hb]
  exact (minimum hb g).choose_spec

theorem unique (hb : b ∈ J) (hw : w ∈ J) (h : objective b g w ≤ m b g) :
    w = select b g := by
  by_contra ne
  obtain ⟨hv,hv'⟩ := selected hb g
  have u : (w+select b g)/2 ∈ J := by
    constructor <;> linarith [hw.1,hw.2,hv.1,hv.2]
  have s := strict_D diamond_bulk.convex
    (show (b,w) ∈ MixedSquare.square from ⟨abs_le.mpr hb,abs_le.mpr hw⟩)
    (show (b,select b g) ∈ MixedSquare.square from ⟨abs_le.mpr hb,abs_le.mpr hv⟩)
    (fun e => ne (congrArg Prod.snd e))
  simp only [add_self_div_two] at s
  have l := hv' _ u
  unfold m objective at h l
  linarith only [s,h,l]

theorem select_zero (hb : b ∈ J) : select b 0 = b/3 := by
  by_contra ne
  obtain ⟨hw,h⟩ := selected hb 0
  obtain ⟨v,hv,lt⟩ := descent (averaging diamond_bulk.convex) hb hw ne
  exact lt.not_ge (by simpa [m,objective] using h v hv)

theorem rho_zero (hb : b ∈ J) : rho b 0 = 0 := by rw [rho,select_zero hb,sub_self]

theorem select_continuous :
    ContinuousOn (fun p : ℝ × ℝ => select p.1 p.2) (J ×ˢ univ) := by
  let X := ↥(J ×ˢ (univ : Set ℝ))
  let : CompactSpace ↥J := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := fun q : X × ↥J => objective q.1.val.1 q.1.val.2 q.2.val
  have c : Continuous E := by
    have cb : Continuous (fun q : X × ↥J => q.1.val.1) := by unfold X; fun_prop
    have cw : Continuous (fun q : X × ↥J => q.2.val) := by fun_prop
    exact (continuous_D cb cw (fun q => q.1.property.1) (fun q => q.2.property)).sub
      (show Continuous (fun q : X × ↥J => q.1.val.2*(q.2.val-q.1.val.1/3)) by unfold X; fun_prop)
  let G := {q : X × ↥J | ∀ v : ↥J, E q ≤ E (q.1,v)}
  have closed : IsClosed G := by
    unfold G
    rw [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le c (c.comp (continuous_fst.prodMk continuous_const))
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro s hs
  have e : (J ×ˢ univ).domRestrict (fun p : ℝ × ℝ => select p.1 p.2) ⁻¹' s =
      Prod.fst '' (G ∩ {q : X × ↥J | q.2.val ∈ s}) := by
    ext p
    obtain ⟨hw,l⟩ := selected p.property.1 p.val.2
    constructor
    · exact fun h => ⟨(p,⟨_,hw⟩),⟨fun v => l _ v.property,h⟩,rfl⟩
    rintro ⟨⟨p,v⟩,⟨hv,hs'⟩,rfl⟩
    change select p.val.1 p.val.2 ∈ s
    rw [← unique p.property.1 v.property (hv ⟨_,hw⟩)]
    exact hs'
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter
    (hs.preimage (continuous_subtype_val.comp continuous_snd)))

theorem rho_continuous : ContinuousOn (fun p : ℝ × ℝ => rho p.1 p.2) (J ×ˢ univ) :=
  select_continuous.sub (continuous_fst.div_const 3).continuousOn

theorem m_continuous : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (J ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have c := continuousOn_iff_continuous_domRestrict.mp select_continuous
  exact (continuous_D continuous_subtype_val.fst c (fun p => p.property.1)
    (fun p => (selected p.property.1 p.val.2).1)).sub
    (continuous_subtype_val.snd.mul (c.sub (continuous_subtype_val.fst.div_const 3)))

/-- Uniform in the mean, even without convergence of the slow coordinates. -/
theorem rho_small {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ b ∈ J, ∀ g : ℝ, |g| < δ → |rho b g| < ε := by
  have u := (show IsCompact (J ×ˢ J) from isCompact_Icc.prod isCompact_Icc)
    |>.uniformContinuousOn_of_continuous (rho_continuous.mono
      (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp u ε he
  refine ⟨min d (1/2),by positivity,?_⟩
  intro b hb g hg
  have l := lt_min_iff.mp hg
  have e := h (x := (b,g)) ⟨hb,abs_le.mp l.2.le⟩ (y := (b,0))
    ⟨hb,show (0:ℝ) ∈ J by unfold J; norm_num⟩
    (by simp [Prod.dist_eq,l.1])
  simpa [Real.dist_eq,rho_zero hb] using e

theorem rho_limit {B G : ℕ → ℝ} (hb : ∀ n, B n ∈ J) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun n => rho (B n) (G n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := rho_small he
  filter_upwards [Metric.tendsto_nhds.mp hg δ hd] with n hn
  simpa [Real.dist_eq] using h _ (hb n) _ (by simpa [Real.dist_eq] using hn : |G n| < δ)

end
end IceEntropy.DiamondBackground
