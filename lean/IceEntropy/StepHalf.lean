module

public import IceEntropy.StepProblem
public import IceEntropy.PlaneUnfold
public import IceEntropy.PlaneOrder
public import IceEntropy.PlaneStripActions
public import IceEntropy.TentCompare

/-! Reflecting across the bottom turns a Dirichlet competitor into
a competitor for the point constraint. -/

@[expose] public section
namespace IceEntropy.StepProblem
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneClass
noncomputable section
variable {a : ℝ} {U V L M : P → ℝ}

theorem half_energy (m : Medium L) (h : Solution L a U)
    (sym : ∀ x ∈ Icc (-1/4:ℝ) (1/4), ∀ z, U (x,-z) = U (x,z)) :
    energy L strip U = 2 * energy L half U := by
  have u := h.pin.lip
  have i : FiniteCost L half U :=
    IntegrableOn.mono_set h.finite (Set.prod_mono Subset.rfl (subset_univ _))
  have e : EqOn U (unfoldZ U) strip := by
    rintro ⟨x,z⟩ ⟨hx,_⟩
    rcases le_total z 0 with hz|hz
    · simp only [unfoldZ,abs_of_nonpos hz,sym x (Ico_subset_Icc_self hx)]
    · simp only [unfoldZ,abs_of_nonneg hz]
  have co := equal_cost u (u.unfoldZ m.mat.z.le) (measurableSet_Ico.prod MeasurableSet.univ) e L
  exact (integral_congr_ae co).trans (energy_unfoldZ m.mat u m.even interval i)

theorem Solution.dirichlet (m : Medium L) (h : Solution L a U)
    (sym : ∀ x ∈ Icc (-1/4:ℝ) (1/4), ∀ z, U (x,-z) = U (x,z)) :
    Dirichlet (1/2) (1/2) L half U := by
  have i : FiniteCost L half U :=
    IntegrableOn.mono_set h.finite (Set.prod_mono Subset.rfl (subset_univ _))
  refine ⟨⟨h.pin.lip,fun _ _ => rfl⟩,i,?_⟩
  intro V hV iV
  obtain ⟨v,bd⟩ := hV
  rw [strip_frontier (by norm_num : (-1/4:ℝ) < 1/4)] at bd
  have p : Pinned a (unfoldZ V) := by
    refine ⟨v.unfoldZ m.mat.z.le,?_,?_⟩
    · have e : U (0,0) = V (0,0) := bd (.inl ⟨by norm_num,rfl⟩)
      simpa only [unfoldZ,abs_zero] using e.symm.trans h.pin.center
    · intro z
      have e : U (-1/4,|z|) = V (-1/4,|z|) := bd (.inr ⟨Or.inl rfl,abs_nonneg _⟩)
      have f : U (1/4,|z|) = V (1/4,|z|) := bd (.inr ⟨Or.inr rfl,abs_nonneg _⟩)
      exact ⟨e.symm.trans (h.pin.sides _).1,f.symm.trans (h.pin.sides _).2⟩
  have lo := h.2.2 _ p ((finite_unfoldZ m.mat v m.even interval).mpr iV)
  rw [half_energy m h sym,energy_unfoldZ m.mat v m.even interval iV] at lo
  exact le_of_mul_le_mul_left lo (by norm_num)

theorem Dirichlet_congr {b d : ℝ} {D : Set P}
    (h : Dirichlet b d L D U) (v : Lip b d V) (md : MeasurableSet D)
    (he : EqOn U V (closure D)) : Dirichlet b d L D V := by
  have co := equal_cost h.lip v md (he.mono subset_closure) L
  refine ⟨⟨v,fun _ _ => rfl⟩,Integrable.congr h.finite co,?_⟩
  intro W hw iw
  exact (integral_congr_ae co.symm).trans_le
    (h.2.2 W ⟨hw.1,(he.mono frontier_subset_closure).trans hw.2⟩ iw)

def central (U : P → ℝ) (p : P) := U (max (-1/4) (min (1/4) p.1),max p.2 0)

theorem central_lip (h : BoundedSlope U) : BoundedSlope (central U) := by
  constructor
  · intro x y z
    refine (h.x _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [max_comm (-1/4),max_comm (-1/4)]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [min_comm (1/4),min_comm (1/4)]
    simpa using (abs_min_sub_min_le_max x (1/4) y (1/4))
  · intro x z t
    exact (h.z _ _ _).trans (mul_le_mul_of_nonneg_left
      (abs_max_sub_max_le_abs _ _ _) (by norm_num))

theorem central_eq (U : P → ℝ) {x z : ℝ} (hx : x ∈ Icc (-1/4:ℝ) (1/4)) (hz : 0 ≤ z) :
    central U (x,z) = U (x,z) := by
  simp only [central,min_eq_right hx.2,max_eq_right hx.1,max_eq_left hz]

theorem central_dirichlet (h : Dirichlet (1/2) (1/2) L half U) :
    Dirichlet (1/2) (1/2) L half (central U) := by
  apply Dirichlet_congr h (central_lip h.lip) (measurableSet_Ico.prod measurableSet_Ioi)
  unfold half interval
  rw [closure_prod_eq,closure_Ico (by norm_num : (-1/4:ℝ) ≠ 1/4),closure_Ioi]
  exact fun _ hp => (central_eq _ hp.1 hp.2).symm

end
end IceEntropy.StepProblem
