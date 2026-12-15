module

public import IceEntropy.FastAnchor

/-! A small change of the mean can be implemented by contracting the height and adding a linear drift. Coordinate bounds are preserved, including saturated slopes. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open PlaneClass (energy)
open PlaneClass (Admits cost_flatten slope_shift)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {R : ℝ → ℝ → ℝ} {F M U : P → ℝ} {ξ b j y : ℝ}
  {L : P → ℝ} {β : ℕ → ℝ}

def ratio (B b : ℝ) := min 1 (|b-B|/(1/2-|B|))

def offset (B b : ℝ) := b - (1-ratio B b)*B

def change (B b : ℝ) (W : P → ℝ) (p : P) := (1-ratio B b)*W p + offset B b*p.1

def transform (B b : ℝ) (u : P) : P :=
  ((1-ratio B b)*u.1+offset B b,(1-ratio B b)*u.2)

theorem ratio_bound (h : |B| < 1/2) (l : |b| ≤ 1/2) :
    ratio B b ∈ Set.Icc (0:ℝ) 1 ∧ |offset B b| ≤ ratio B b*(1/2) := by
  have p := sub_pos.mpr h
  have n : 0 ≤ ratio B b := le_min zero_le_one (by positivity)
  refine ⟨⟨n,min_le_left _ _⟩,?_⟩
  rcases lt_or_ge (|b-B|/(1/2-|B|)) 1 with t|t
  · have e : |b-B| = ratio B b*(1/2-|B|) := by
      rw [ratio,min_eq_right t.le,div_mul_cancel₀ _ p.ne']
    rw [offset,show b-(1-ratio B b)*B = (b-B)+ratio B b*B by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg n]
    linarith only [e]
  simpa only [offset,ratio,min_eq_left t,sub_self,zero_mul,sub_zero,one_mul] using l

theorem change_lip (h : |B| < 1/2) (l : |b| ≤ 1/2) (u : Lip (1/2) 1 U) :
    Lip (1/2) 1 (change B b U) := by
  obtain ⟨⟨n,q⟩,e⟩ := ratio_bound h l
  have f := sub_nonneg.mpr q
  constructor
  · intro x y z
    simp only [change,add_sub_add_comm,← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg f]
    exact (add_le_add (mul_le_mul_of_nonneg_left (u.x x y z) f)
      (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by ring)
  intro x y z
  simp only [change,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg f]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ n)).trans (u.z x y z)

theorem change_period (w : Period 1 B U) (b : ℝ) : Period 1 b (change B b U) := by
  intro x y
  simp only [change,w x y,offset]
  ring

theorem ratio_limit (l : Tendsto β atTop (𝓝 B)) :
    Tendsto (fun n => ratio B (β n)) atTop (𝓝 0) := by
  simpa only [ratio,sub_self,abs_zero,zero_div,min_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (1:ℝ))).min ((l.sub_const B).abs.div_const (1/2-|B|))

theorem offset_limit (l : Tendsto β atTop (𝓝 B)) :
    Tendsto (fun n => offset B (β n)) atTop (𝓝 0) := by
  simpa only [offset,sub_zero,one_mul,sub_self] using
    l.sub (((ratio_limit l).const_sub 1).mul_const B)

theorem change_limit (l : Tendsto β atTop (𝓝 B)) (U : P → ℝ) (p : P) :
    Tendsto (fun n => change B (β n) U p) atTop (𝓝 (U p)) := by
  simpa only [change,sub_zero,one_mul,zero_mul,add_zero] using
    (((ratio_limit l).const_sub 1).mul_const (U p)).add ((offset_limit l).mul_const p.1)

end
end IceEntropy.Fast
