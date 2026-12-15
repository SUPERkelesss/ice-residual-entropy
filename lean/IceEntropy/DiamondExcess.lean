module

public import IceEntropy.DiamondSupport
import all IceEntropy.SquareCost
import Mathlib.Tactic.FinCases

/-! A uniform gap for TR (1). At a midpoint the affine part cancels,
so compactness is only needed for pairs of currents, independently of
the choice or convergence of supporting slopes. -/

@[expose] public section
namespace IceEntropy.DiamondBackground
open Set SquareCost PairGraph
noncomputable section
variable {b g ξ : ℝ} {a : Tilt}

def reference (b g : ℝ) : Tilt :=
  ![1/2-select b g, 1/2+(select b g-b)/2, 1/2+(select b g-b)/2, 1/2+b]

def excess (b g ξ : ℝ) (a : Tilt) :=
  bulkP 0 - entropy a - g*((a 1+a 2-2*a 0)/3) - m b g - ξ*(a 3-1/2-b)

theorem reference_mem (hb : b ∈ J) (g : ℝ) : reference b g ∈ domain :=
  feasible_mem (feasible hb (selected hb g).1)

theorem reference_zero (b g ξ : ℝ) : excess b g ξ (reference b g) = 0 := by
  unfold excess m objective D diamondCost reference
  simp
  ring

theorem excess_nonneg (h : Supports b g ξ) (ha : a ∈ domain) : 0 ≤ excess b g ξ a := by
  have hy : a 3-1/2 ∈ J := by constructor <;> linarith [(ha.1 3).1,(ha.1 3).2]
  have s := ha.2
  rw [Fin.sum_univ_four] at s
  have v : Feasible (a 0) (a 1) (a 2) (1/2+(a 3-1/2)) := by
    rw [show 1/2+(a 3-1/2)=a 3 by ring]
    exact ⟨ha.1 _,ha.1 _,ha.1 _,ha.1 _,s⟩
  have p := (h _ hy).trans (lower hy v g)
  have e : (![a 0,a 1,a 2,1/2+(a 3-1/2)] : Tilt) = a := by
    rw [show 1/2+(a 3-1/2)=a 3 by ring]
    funext i; fin_cases i <;> rfl
  rw [diamondCost,e] at p
  unfold excess
  linarith only [p]

private def margin : Set Tilt :=
  {a | ∀ i, i ≠ 3 → a i ∈ Icc (1/4:ℝ) (3/4)}

private theorem margin_closed : IsClosed margin := by
  unfold margin
  rw [ofPred_forall]
  refine isClosed_iInter fun i => ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_Icc.preimage (continuous_apply i)

private theorem reference_margin (hb : b ∈ J) (hg : |rho b g| < 1/20) :
    reference b g ∈ margin := by
  have e : (1/2+(select b g-b)/2+(1/2+(select b g-b)/2)-2*(1/2-select b g))/3 =
      rho b g := by unfold rho; ring
  obtain ⟨_,_,l,r⟩ := horizontal_margin hb hg (feasible hb (selected hb g).1)
    (by rw [e]; exact le_rfl)
  intro i ne
  fin_cases i
  · exact Ioo_subset_Icc_self l
  · exact Ioo_subset_Icc_self r
  · exact Ioo_subset_Icc_self r
  · exact (ne rfl).elim

private theorem midpoint_gap {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ x ∈ domain ∩ margin, ∀ y ∈ domain, ε ≤ dist x y →
      d ≤ entropy (PairGraph.midpoint x y) - (entropy x + entropy y)/2 := by
  let K := ((domain ∩ margin) ×ˢ domain) ∩ {p : Tilt × Tilt | ε ≤ dist p.1 p.2}
  let f (p : Tilt × Tilt) :=
    entropy (PairGraph.midpoint p.1 p.2) - (entropy p.1 + entropy p.2)/2
  have k : IsCompact K := ((compact_domain.inter_right margin_closed).prod compact_domain).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have c : Continuous (fun p : Tilt × Tilt => PairGraph.midpoint p.1 p.2) := by
    unfold PairGraph.midpoint
    fun_prop
  have c₁ : ContinuousOn (fun p => entropy p.1) K :=
    entropy_continuous.comp continuous_fst.continuousOn (fun _ h => h.1.1.1)
  have c₂ : ContinuousOn (fun p => entropy p.2) K :=
    entropy_continuous.comp continuous_snd.continuousOn (fun _ h => h.1.2)
  have cm : ContinuousOn (fun p => entropy (PairGraph.midpoint p.1 p.2)) K :=
    entropy_continuous.comp c.continuousOn (fun _ h => midpoint_mem h.1.1.1 h.1.2)
  have cf : ContinuousOn f K := cm.sub ((c₁.add c₂).div_const 2)
  by_cases u : K.Nonempty
  · obtain ⟨⟨x,y⟩,⟨⟨⟨hx,hm⟩,hy⟩,hd⟩,least⟩ := k.exists_isMinOn u cf
    refine ⟨f (x,y),?_,?_⟩
    swap
    · intro a ha b hb h
      change f (x,y) ≤ f (a,b)
      exact least (show (a,b) ∈ K from ⟨⟨ha,hb⟩,h⟩)
    have fixed (i : Fin 4) (a : FacetStrict.Shared (x i) (y i)) : i = 3 := by
      by_contra n
      obtain ⟨l,r⟩ := hm i n
      rcases a.2 with e|e <;> linarith
    exact sub_pos.mpr (entropy_strict hx hy (dist_pos.mp (he.trans_le hd))
      (fun i j n l r => n ((fixed i l).trans (fixed j r).symm)))
  exact ⟨1,one_pos,fun x hx y hy hd => (u ⟨(x,y),⟨hx,hy⟩,hd⟩).elim⟩

/-- A single small-force interval works for every mean. The positive gap
at distance ε is uniform in the force, mean, and supporting slope. -/
theorem uniform_gap :
    ∃ δ > 0, ∀ ε > 0, ∃ d > 0, ∀ b ∈ J, ∀ g : ℝ, |g| < δ → ∀ ξ, Supports b g ξ →
      ∀ a ∈ domain, ε ≤ dist (reference b g) a → d ≤ excess b g ξ a := by
  obtain ⟨δ,hd,h⟩ := rho_small (by norm_num : (0:ℝ) < 1/20)
  refine ⟨δ,hd,?_⟩
  intro ε he
  obtain ⟨d,hp,gap⟩ := midpoint_gap he
  refine ⟨2*d,by positivity,?_⟩
  intro b hb g hg ξ hs a ha far
  have hr := reference_mem hb g
  have s := gap _ ⟨hr,reference_margin hb (h b hb g hg)⟩ a ha far
  have p := excess_nonneg hs (midpoint_mem hr ha)
  have z := reference_zero b g ξ
  unfold excess at p z ⊢
  unfold PairGraph.midpoint at p s
  linarith only [s,p,z]

theorem excess_zero_iff :
    ∃ δ > 0, ∀ b ∈ J, ∀ g : ℝ, |g| < δ → ∀ ξ, Supports b g ξ →
      ∀ a ∈ domain, excess b g ξ a = 0 ↔ a = reference b g := by
  obtain ⟨δ,hd,gap⟩ := uniform_gap
  refine ⟨δ,hd,?_⟩
  intro b hb g hg ξ hs a ha
  constructor
  · intro e
    by_contra ne
    obtain ⟨d,hp,h⟩ := gap _ (dist_pos.mpr (Ne.symm ne))
    exact hp.not_ge ((h b hb g hg ξ hs a ha le_rfl).trans_eq e)
  rintro rfl
  exact reference_zero _ _ _

end
end IceEntropy.DiamondBackground
