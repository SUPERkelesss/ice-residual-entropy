module

public import IceEntropy.StepHalf
public import IceEntropy.StepOrder
public import IceEntropy.StepConvex
public import IceEntropy.CylinderGeometry
public import IceEntropy.PhysicalCorners

/-! The slow test excludes a two-slope trace for every strictly interior
positive prescribed amplitude. -/

@[expose] public section
namespace IceEntropy.StepProblem
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneClass
noncomputable section
variable {a : ℝ} {U V L M : P → ℝ}

open DerivedDensities
variable {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ} {S : ℝ} {F : P → ℝ}

def trace (U : P → ℝ) (x : ℝ) := U (x,0)

theorem Solution.above (m : Medium L) (h : Solution L a U) (ha : 0 ≤ a)
    (x : ℝ) (hx : x ∈ Icc (-1/4:ℝ) (1/4)) (z : ℝ) : U (x,z) ≤ U (x,0) := by
  rcases le_total z 0 with hz|hz
  · rw [← h.even_z m x hx z]
    exact h.upper m ha x hx _ (neg_nonneg.mpr hz)
  · exact h.upper m ha x hx z hz

theorem Solution.central_trace (m : Medium L) (h : Solution L a U) (ha : a < 1/8)
    (tent : EqOn (trace U) (fun x => max (a-x/2) 0) (Icc 0 (1/4))) (x : ℝ) :
    central U (x,0) = max (a-|x|/2) 0 := by
  rcases lt_or_ge x (-1/4) with h₁|h₁
  · rw [abs_of_neg (by linarith : x < 0),max_eq_right (by linarith : a- -x/2 ≤ 0)]
    simp only [central,min_eq_right (by linarith : x ≤ 1/4),max_eq_left h₁.le]
    exact (h.pin.sides _).1
  rcases le_or_gt x (1/4) with h₂|h₂
  · rw [central_eq U ⟨h₁,h₂⟩ le_rfl]
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx,← h.even_x m x ⟨h₁,h₂⟩ 0]
      exact tent (show -x ∈ Icc 0 (1/4) by constructor <;> linarith)
    · rw [abs_of_nonneg hx]
      exact tent ⟨hx,h₂⟩
  · rw [abs_of_pos (by linarith : 0 < x),max_eq_right (by linarith : a-x/2 ≤ 0)]
    simp only [central,min_eq_left h₂.le,max_eq_right (by norm_num : (-1/4:ℝ) ≤ 1/4)]
    exact (h.pin.sides _).2

theorem physical_tent (m : Medium (normalized M)) (h : Solution (normalized M) a U)
    (ha : 0 < a) (hb : a < 1/8)
    (tent : EqOn (trace U) (fun x => max (a-x/2) 0) (Icc 0 (1/4))) :
    PhysicalCorners.Tent a M (height (shift (-2*a) 0 (central U))) := by
  let W := shift (-2*a) 0 (central U)
  have lip : BoundedSlope W := (central_lip h.pin.lip).shift _ _
  have core := central_dirichlet (h.dirichlet m (h.even_z m))
  have raw := core.translate (by norm_num) (-2*a)
  have opt : Dirichlet (1/2) (1/2) (normalized M)
      (Ico (-1/4+2*a) (1/4+2*a) ×ˢ Ioi 0) W := by
    simpa only [W,neg_mul,sub_neg_eq_add] using raw
  have inside (x : ℝ) : max (-1/4:ℝ) (min (1/4) x) ∈ Icc (-1/4:ℝ) (1/4) :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨?_,⟨fun x y z _ => lip.x x y z,fun x z t _ _ => lip.z x z t⟩,?_,?_,
    tent_compare ha hb m.mat opt,?_⟩
  · intro x
    simp only [height,shift,add_zero,h.central_trace m hb tent,TentOrder.bottom]
    rcases le_total (x + -2*a) 0 with hx|hx
    · rw [abs_of_nonpos hx,min_eq_left (by linarith)]
      ring_nf
    · rw [abs_of_nonneg hx,min_eq_right (by linarith)]
      ring_nf
  · intro x z hz
    simp only [height,shift,central,add_zero,max_eq_left hz]
    exact (h.bounds m ha.le _ (inside _) z).1
  · intro x z hz
    simp only [height,shift,central,add_zero,max_eq_left hz,max_self]
    exact h.upper m ha.le _ (inside _) _ hz
  · have e : LimitCoordinates.extend (height W) = W := by
      funext p
      simp only [LimitCoordinates.extend,height,W,shift,central,max_assoc,max_self]
    change PhysicalPatch.Near _ _ _ (LimitCoordinates.extend (height W))
    rw [e]
    exact opt.strip_near m.mat (by linarith) (by linarith) (c := 0) (d := M (0,0))
      (by intro p; unfold normalized; ring)

theorem Solution.intermediate (hc : Bulk C S) (hd : Data C R F M)
    (h : Solution (normalized M) a U) (ha : 0 < a) (hb : a < 1/8)
    {P : ℝ → Prop} (good : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) (1/4)), P x) :
    ∃ x ∈ Ioo (0:ℝ) (1/4), P x ∧ HasDerivAt (trace U) (deriv (trace U) x) x ∧
      0 < -deriv (trace U) x ∧ -deriv (trace U) x < 1/2 := by
  have m := medium hc hd
  have cv : ConvexOn ℝ (Icc 0 (1/4)) (trace U) := h.convex m (h.above m ha.le)
  have en : trace U (1/4) = 0 := (h.pin.sides 0).2
  have anti := antitone_of_convex cv
    (fun x hx => (h.bounds m ha.le x ⟨le_trans (by norm_num) hx.1,hx.2⟩ 0).1) en
  have lip : LipschitzOnWith (1/2) (trace U) (Icc 0 (1/4)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simpa only [Real.dist_eq,trace,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      using h.pin.lip.x x y 0
  exact TentProfile.exists_slope cv anti lip h.pin.center en
    (fun tent => PhysicalCorners.tent_chart hd ha (physical_tent m h ha hb tent)) good

end
end IceEntropy.StepProblem
