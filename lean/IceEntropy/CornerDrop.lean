module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The second test of plane-corners.md §5, after angular rigidity.

The local replacement and bounded support arguments that permit
applying rigidity in the unsaturated regions are written proofs.
Here we handle the two unbounded rays, the junction, the inserted
interval and the limiting transverse average estimate.
-/

public section
namespace IceEntropy.CornerDrop
open MeasureTheory Filter Topology Set
noncomputable section

/-- d is the vertical drop as a function of distance along either ray
of the rescaled corner. On any unsaturated half-ray the angular
rigidity argument gives collinearity of every ordered triple. -/
structure Ray (d : ℝ → ℝ) : Prop where
  cont : Continuous d
  ran : ∀ x, 0 ≤ x → d x ∈ Icc 0 1
  mono : ∀ x y, 0 ≤ x → x ≤ y → d y ≤ d x
  line : ∀ x y z, 0 < x → x ≤ y → y ≤ z → d x < 1 →
    (d x - d y)*(z-x) = (d x - d z)*(y-x)

variable {d : ℝ → ℝ}

/-- A bounded affine tail cannot have negative slope. -/
theorem flat (r : Ray d) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : d x < 1) :
    d y = d x := by
  refine le_antisymm (r.mono x y hx.le hy) ?_
  by_contra! h
  have pos := sub_pos.mpr h
  let z := y + 1 + d x*(y-x)/(d x - d y)
  have hyz : y ≤ z := by
    unfold z
    have z₀ := (r.ran x hx.le).1
    have z₁ := sub_nonneg.mpr hy
    have hz := div_nonneg (mul_nonneg z₀ z₁) pos.le
    linarith
  have h₁ := r.line x y z hx hy hyz hd
  have h₂ : (d x-d z)*(y-x) ≤ d x*(y-x) :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (r.ran z ((hx.le.trans hy).trans hyz)).1)
      (sub_nonneg.mpr hy)
  have h₃ : d x*(y-x)/(d x-d y) < z-x := by unfold z; linarith
  have h₄ := (div_lt_iff₀ pos).mp h₃
  linarith only [h₁,h₂,h₄]

/-- If there were a strict fall, a point at the intermediate level would
already start a flat unsaturated half-ray. -/
theorem constant (r : Ray d) (x : ℝ) (hx : 0 ≤ x) : d x = d 0 := by
  refine le_antisymm (r.mono 0 x le_rfl hx) ?_
  by_contra! no
  have mid : (d x+d 0)/2 ∈ Icc (d x) (d 0) :=
    ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc' hx r.cont.continuousOn mid
  have hpos : 0 < z := by
    refine lt_of_le_of_ne hz.1 ?_
    rintro rfl
    linarith
  have below : d z < 1 := by linarith [(r.ran 0 le_rfl).2]
  linarith [flat r hpos hz.2 below]

/-- The only compatible profile has full vertical drop everywhere.
At an unsaturated junction the local affine segment supplied by
rigidity would have to agree with a kink on both sides. -/
theorem full_drop (h : ℝ → ℝ)
    (left : Ray (fun x => -x/2 - h (-x))) (right : Ray (fun x => -h x))
    (junction : -h 0 < 1 → ∃ r : ℝ, 0 < r ∧ h (-r) + h r = 2*h 0) :
    ∀ x, h x = min (x/2) 0 - 1 := by
  have hl (x) (hx : 0 ≤ x) : -x/2 - h (-x) = -h 0 := by
    simpa using constant left x hx
  have hr (x) (hx : 0 ≤ x) : -h x = -h 0 := constant right x hx
  have eq : -h 0 = 1 := by
    refine le_antisymm (right.ran 0 le_rfl).2 ?_
    by_contra! no
    obtain ⟨r,pos,mid⟩ := junction no
    linarith [hl r pos.le,hr r pos.le]
  intro x
  rcases le_total x 0 with hx|hx
  · rw [min_eq_left (by linarith : x/2 ≤ 0)]
    have he := hl (-x) (neg_nonneg.mpr hx)
    rw [neg_neg] at he
    linarith
  · rw [min_eq_right (by linarith : 0 ≤ x/2)]
    linarith [hr x hx]

/-- The inserted segment and the plane above it. -/
def plane (τ x z : ℝ) := x/4 - τ/16 - 11/12*z

theorem segment (τ x : ℝ) :
    plane τ x 0 ≤ min (x/2) 0 ↔ x ∈ Icc (-τ/4) (τ/4) := by
  unfold plane
  rw [le_min_iff,mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem top (τ x : ℝ) : min (x/2) 0 - 47/48*τ ≤ plane τ x τ := by
  unfold plane
  linarith [min_le_left (x/2) 0, min_le_right (x/2) 0]

theorem sides {τ x z : ℝ} (hτ : 0 ≤ τ) (hx : x = -4*τ ∨ x = 4*τ)
    (hz : z ≤ τ) : min (x/2) 0 ≤ plane τ x z := by
  unfold plane
  rcases hx with e|e
  · exact (min_le_left (x/2) 0).trans (by linarith)
  · exact (min_le_right (x/2) 0).trans (by linarith)

theorem drop {τ x t v : ℝ} (hx : x ∈ Icc (-τ/4) (τ/4)) (ht : 0 < t)
    (hv : v ≤ plane τ x t) :
    11/12 ≤ (min (min (x/2) 0) (plane τ x 0) - v)/t := by
  rw [min_eq_right ((segment τ x).mpr hx),le_div_iff₀ ht]
  unfold plane at *
  linarith

/-- In an averaged feasible lift C, a₂ can only increase r. -/
theorem lift {b j r a₂ : ℝ} (he : r = 2*b/3 + j - 1 + 2*a₂)
    (ha : 0 ≤ a₂) (hj : 11/12 ≤ j) : 1/12 + 2/3*(b-1/4) ≤ r := by
  linarith

/-- The width is τ/2, the limiting mean of b is 1/4, and the
other two constant-slope intervals have a vanishing lower error.
This is a lower-limit estimate in epsilon form along any filter. -/
theorem response {α : Type*} {l : Filter α} {b r err total : α → ℝ}
    {τ : ℝ} (hτ : 0 < τ)
    (hb : Tendsto b l (𝓝 (1/4))) (he : Tendsto err l (𝓝 0))
    (hl : ∀ᶠ t in l, 1/12 + 2/3*(b t-1/4) ≤ r t)
    (hi : ∀ᶠ t in l, τ/2*r t - err t ≤ total t) :
    ∀ c < τ/24, ∀ᶠ t in l, c < total t := by
  have tend : Tendsto (fun t => τ/2*(1/12 + 2/3*(b t-1/4)) - err t) l (𝓝 (τ/24)) := by
    have hz := (((hb.sub_const (1/4 : ℝ)).const_mul (2/3)).const_add (1/12)).const_mul (τ/2)
    convert hz.sub he using 2
    ring
  intro c hc
  filter_upwards [tend.eventually_const_lt hc,hl,hi] with t ht h₁ h₂
  exact ht.trans_le ((sub_le_sub (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ τ/2 by positivity))
    (le_refl (err t))).trans h₂)

end
end IceEntropy.CornerDrop
