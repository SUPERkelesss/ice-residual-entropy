module

public import IceEntropy.SquareCost
import all IceEntropy.SquareCost
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Order.IntermediateValue

/-! Endpoint contributions in plane-corners §5.2. Only affine lower
bounds in the first coordinate need to pass through the averages. -/

@[expose] public section
namespace IceEntropy.EndpointAverage
open SquareCost Set Filter Topology
noncomputable section

def Rectangle := J ×ˢ Icc (-1 : ℝ) 1

structure EndpointData (R : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) Rectangle
  left : ∀ j ∈ Icc (-1 : ℝ) 1, R 0 j = 0
  right : ∀ j ∈ Icc (-1 : ℝ) 1, 0 ≤ R (1/2) j

variable {R : ℝ → ℝ → ℝ}

/-- The maximum of the distance to the nearer end and ε+R has
a strictly positive minimum. Where R drops below -ε the distance
therefore pays for a uniform bound on the negative part of R. -/
theorem uniform_lower (h : EndpointData R) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ b ∈ Icc (0 : ℝ) (1/2), ∀ j ∈ Icc (-1 : ℝ) 1,
      -ε - M*b ≤ R b j ∧ -ε - M*(1/2-b) ≤ R b j := by
  let K := Icc (0 : ℝ) (1/2) ×ˢ Icc (-1 : ℝ) 1
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(0,0), ⟨le_rfl, by norm_num⟩, by norm_num⟩
  have hs : K ⊆ Rectangle := by
    rintro ⟨b,j⟩ ⟨⟨lb,ub⟩,hj⟩
    exact ⟨⟨le_trans (by norm_num) lb, ub⟩, hj⟩
  have hc := h.cont.mono hs
  let g := fun p : ℝ × ℝ => max (min p.1 (1/2-p.1)) (ε + R p.1 p.2)
  have hg : ContinuousOn g K :=
    (continuous_fst.continuousOn.inf (continuousOn_const.sub continuous_fst.continuousOn)).sup
      (continuousOn_const.add hc)
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hn hg
  obtain ⟨q,_,hq⟩ := hk.exists_isMinOn hn hc
  have hp0 : 0 < g p := by
    obtain ⟨⟨lb,ub⟩,hj⟩ := hp
    unfold g
    rcases lb.eq_or_lt with l | l
    · exact lt_max_of_lt_right (by rw [← l, h.left _ hj]; linarith)
    rcases ub.eq_or_lt with r | r
    · exact lt_max_of_lt_right (by rw [r]; linarith [h.right _ hj])
    exact lt_max_of_lt_left (lt_min l (sub_pos.mpr r))
  let M := (|R q.1 q.2| + 1) / g p
  have hm : 0 < M := div_pos (by linarith [abs_nonneg (R q.1 q.2)]) hp0
  refine ⟨M,hm,?_⟩
  intro b hb j hj
  have hmem : (b,j) ∈ K := ⟨hb,hj⟩
  have aux : ∀ d : ℝ, 0 ≤ d → min b (1/2-b) ≤ d → -ε - M*d ≤ R b j := by
    intro d hd hl
    have hbound : g p ≤ max (min b (1/2-b)) (ε + R b j) := hmin hmem
    rcases le_max_iff.mp hbound with h₁ | h₂
    · have hm' := mul_le_mul_of_nonneg_left (h₁.trans hl) hm.le
      have id : M * g p = |R q.1 q.2| + 1 := div_mul_cancel₀ _ hp0.ne'
      have hq' : R q.1 q.2 ≤ R b j := hq hmem
      linarith [neg_le_abs (R q.1 q.2)]
    · linarith [mul_nonneg hm.le hd]
  exact ⟨aux b hb.1 (min_le_left _ _), aux _ (sub_nonneg.mpr hb.2) (min_le_right _ _)⟩

/-- This formulation also works for integration on a restricted class
of functions, since only affine comparisons for this pair are needed. -/
def RespectsBounds {W : Type*} (b r : W → ℝ) (B Q : ℝ) : Prop :=
  ∀ a c : ℝ, (∀ w, a + c * b w ≤ r w) → a + c * B ≤ Q

theorem of_linear {W : Type*} (A : (W → ℝ) →ₗ[ℝ] ℝ)
    (mono : Monotone A) (norm : A 1 = 1) (b r : W → ℝ) :
    RespectsBounds b r (A b) (A r) := by
  intro a c h
  have le : a • (1 : W → ℝ) + c • b ≤ r := by
    intro w
    simpa using h w
  simpa [map_add, map_smul, norm] using mono le

theorem eventually_lower {ι W : Type*} {l : Filter ι} {b j : ι → W → ℝ}
    {B Q : ι → ℝ} (h : EndpointData R)
    (feas : ∀ᶠ i in l, ∀ w, b i w ∈ Icc (0 : ℝ) (1/2) ∧ j i w ∈ Icc (-1 : ℝ) 1)
    (avg : ∀ᶠ i in l, RespectsBounds (b i) (fun w => R (b i w) (j i w)) (B i) (Q i))
    (lim : Tendsto B l (𝓝 0) ∨ Tendsto B l (𝓝 (1/2))) :
    ∀ ε > 0, ∀ᶠ i in l, -ε ≤ Q i := by
  intro ε he
  obtain ⟨M,_,hl⟩ := uniform_lower h (half_pos he)
  rcases lim with hz | ho
  · have t := (hz.const_mul (-M)).const_add (-(ε/2))
    filter_upwards [feas,avg,t.eventually_const_lt (show -ε < -(ε/2) + -M*0 by linarith)]
      with i hf ha hi
    apply hi.le.trans
    apply ha
    intro w
    linarith [(hl _ (hf w).1 _ (hf w).2).1]
  · have t := (ho.const_mul M).const_add (-(ε/2)-M/2)
    filter_upwards [feas,avg,t.eventually_const_lt
      (show -ε < -(ε/2)-M/2 + M*(1/2) by linarith)] with i hf ha hi
    apply hi.le.trans
    apply ha
    intro w
    linarith [(hl _ (hf w).1 _ (hf w).2).2]

end
end IceEntropy.EndpointAverage
