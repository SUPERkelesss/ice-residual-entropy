module

public import IceEntropy.StepCylinder
public import IceEntropy.PlaneScore
public import IceEntropy.PlaneTraceEq
public import IceEntropy.CylinderSign

/-! An optimizing step potential and the two boundary responses. -/

@[expose] public section
namespace IceEntropy.StepProblem
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneClass
noncomputable section
variable {a : ℝ} {U V L M : P → ℝ}

open DerivedDensities
variable {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ} {S c : ℝ} {F : P → ℝ}

theorem Optimal.common (m : Medium L) (u : Optimal L c U) (v : Optimal L c V) :
    ∀ x ∈ Icc (0:ℝ) 1, trace U x - trace U 0 = trace V x - trace V 0 := by
  have eq := strict_score m.mat m.strict u.lip v.lip u.finite v.finite
  let W := fun p => (U p+V p)/2
  have he : FiniteCost L (cell 1) W →
      (energy L (cell 1) U + energy L (cell 1) V)/2 ≤ energy L (cell 1) W := by
    intro iw
    have p : Period 1 0 W := by
      intro x z
      simp only [W,u.per x z,v.per x z,add_zero]
    have w : Test L W := ⟨u.lip.mid v.lip,p,iw⟩
    have r : Reward c W = (Reward c U + Reward c V)/2 := by
      unfold Reward W
      ring
    linarith only [u.least W w,v.least W w,r]
  have sl := (eq he).mono fun _ e => congrArg Prod.fst e
  exact fun x hx => trace_eq u.lip v.lip m.mat.x.le m.mat.z.le one_pos sl x hx 0 le_rfl

theorem step_response (hc : Bulk C S) (hd : Data C R F M) (ha : a ∈ Ioo 0 (1/8)) :
    ∃ c > 0, ∃ W, Optimal (normalized M) c W ∧
      ∀ V, Optimal (normalized M) c V → ∀ P : ℝ → Prop,
        (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) (1/4)), P x) →
        ∃ x ∈ Ioo (0:ℝ) (1/4), P x ∧ HasDerivAt (trace V) (deriv (trace V) x) x ∧
          0 < -deriv (trace V) x ∧ -deriv (trace V) x < 1/2 := by
  have m := medium hc hd
  obtain ⟨U,h⟩ := exists_solution m (Ioo_subset_Icc_self ha)
  obtain ⟨c,hc',W,w,e⟩ := h.periodic m ha
  refine ⟨c,hc',W,w,?_⟩
  intro V v P good
  obtain ⟨x,hx,hp,dx,lo,hi⟩ := h.intermediate hc hd ha.1 ha.2 good
  have e' : trace V =ᶠ[𝓝 x] fun y => trace U y + (trace V 0-trace W 0) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    have k := w.common m v y ⟨hy.1,hy.2.trans (by norm_num)⟩
    rw [e hy] at k
    linarith
  have d : HasDerivAt (trace V) (deriv (trace U) x) x :=
    (dx.add_const _).congr_of_eventuallyEq e'
  exact ⟨x,hx,hp,by rw [d.deriv]; exact d,by rwa [d.deriv],by rwa [d.deriv]⟩

theorem two_tests (hc : Bulk C S) (hd : Data C R F M) :
    ∃ c > 0, ∃ W, Optimal (normalized M) c W ∧
      ∀ V, Optimal (normalized M) c V → ∀ P : ℝ → Prop,
        (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) (1/4)), P x) →
        ∃ x ∈ Ioo (0:ℝ) (1/4), P x ∧ ∃ B ∈ Ioo (0:ℝ) (1/2),
          HasDerivAt (trace V) (-B) x ∧
          ∃ ξ f U, Material (1/2) 1 (anchor F B ξ) ∧ AngularRays.Slopes f ∧
            Cylinder (1/2) 1 1 B f (anchor F B ξ) U ∧
            ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < PlanarResponse.integral B R
              (VariationalGap.slope (height U)) (VariationalGap.flux (height U)) t := by
  obtain ⟨c,pos,W,w,h⟩ := step_response hc hd (a := 1/16) (by norm_num)
  refine ⟨c,pos,W,w,?_⟩
  intro V v P good
  obtain ⟨x,hx,hp,d,lo,hi⟩ := h V v P good
  exact ⟨x,hx,hp,-deriv (trace V) x,⟨lo,hi⟩,by rw [neg_neg]; exact d,
    positive_slab hc hd lo hi⟩

end
end IceEntropy.StepProblem
