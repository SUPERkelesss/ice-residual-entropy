module

public import IceEntropy.StepTent
public import IceEntropy.StepPositive
public import IceEntropy.StepExtend
public import IceEntropy.StepFold
public import IceEntropy.StepSymmetrize

/-! A positive step force whose periodic optimizer has genuine intermediate
bottom slopes. The full-cylinder comparison is against all finite-energy
periodic Lipschitz heights, with arbitrary additive constant. -/

@[expose] public section
namespace IceEntropy.StepProblem
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneClass
noncomputable section
variable {a : ℝ} {U V L M : P → ℝ}

def Reward (c : ℝ) (U : P → ℝ) := c * (U (0,0) - U (1/2,0))

structure Test (L U : P → ℝ) : Prop where
  lip : BoundedSlope U
  per : Period 1 0 U
  finite : FiniteCost L (cell 1) U

structure Optimal (L : P → ℝ) (c : ℝ) (U : P → ℝ) : Prop extends Test L U where
  least : ∀ W, Test L W →
    energy L (cell 1) U - Reward c U ≤ energy L (cell 1) W - Reward c W

theorem sym_reduce (m : Medium L) (v : Test L V) :
    ∃ y ∈ Icc (-1/8:ℝ) (1/8), ∃ W,
      y = (V (0,0)-V (1/2,0))/2 ∧ Pinned y W ∧ FiniteCost L strip W ∧
        energy L strip W ≤ energy L (cell 1) V := by
  obtain ⟨H,hu,p,anti,ev,eq,i,le⟩ := symmetrize m v.lip v.per v.finite
  have s (z) : H (-1/4,z) = 0 ∧ H (1/4,z) = 0 := by
    have left := anti (-1/4) z
    have right := ev (1/4) z
    rw [show (-1/4:ℝ) + 1/2 = 1/4 by norm_num] at left
    rw [show -(1/4:ℝ) = -1/4 by norm_num] at right
    constructor <;> linarith
  have b := hu.x 0 (1/4) 0
  rw [(s 0).2,sub_zero,abs_le] at b
  have j := (finite_fold m hu p anti).mp i
  refine ⟨H (0,0),?_,unfoldZ H,eq,⟨hu.unfoldZ m.mat.z.le,?_,fun z => s |z|⟩,
    (finite_unfoldZ m.mat hu m.even interval).mpr j,?_⟩
  · norm_num at b
    exact ⟨by linarith [b.1],b.2⟩
  · simp only [unfoldZ,abs_zero]
  · rw [energy_unfoldZ m.mat hu m.even interval j,← energy_fold m hu p anti j]
    exact le

theorem Solution.periodic (m : Medium L) (ha : a ∈ Ioo 0 (1/8)) (h : Solution L a U) :
    ∃ c > 0, ∃ W, Optimal L c W ∧ EqOn (trace W) (trace U) (Icc 0 (1/4)) := by
  obtain ⟨c,hc,low⟩ := force_pos m ha h
  obtain ⟨W,w,p,anti,e⟩ := extend_pin h.pin
  have ec := equal_cost w h.pin.lip (measurableSet_Ico.prod measurableSet_Ioi)
    (show EqOn W U half from fun _ hp => e _ (Ico_subset_Icc_self hp.1) _) L
  have j : FiniteCost L half U :=
    IntegrableOn.mono_set h.finite (Set.prod_mono Subset.rfl (subset_univ _))
  have i : FiniteCost L half W := Integrable.congr j ec.symm
  have e₀ := (e 0 (by norm_num) 0).trans h.pin.center
  have e₁ : W (1/2,0) = -a := by simpa only [zero_add,e₀] using anti 0 0
  have eq : energy L (cell 1) W = energy L strip U := by
    rw [energy_fold m w p anti i,half_energy m h (h.even_z m)]
    exact congrArg ((2:ℝ) * ·) (integral_congr_ae ec)
  refine ⟨c/2,by positivity,W,⟨⟨w,p,(finite_fold m w p anti).mpr i⟩,?_⟩,?_⟩
  · intro V v
    obtain ⟨y,hy,H,ey,g,ig,eg⟩ := sym_reduce m v
    have bound : energy L strip U + c*(y-a) ≤ energy L strip H := by
      rcases le_total 0 y with pos|neg
      · exact low y ⟨pos,hy.2⟩ H g ig
      have pin : Pinned 0 (fun _ => 0) := ⟨lip_const m.mat 0,rfl,fun _ => ⟨rfl,rfl⟩⟩
      have b := low 0 (by norm_num) _ pin (finite_const m.zero strip 0)
      rw [energy_const m.zero] at b
      linarith only [b,mul_nonpos_of_nonneg_of_nonpos hc.le neg,nonnegative_energy m.mat strip g.lip]
    unfold Reward
    rw [eq,e₀,e₁]
    rw [ey] at bound
    linarith only [bound,eg]
  · intro x hx
    exact e x ⟨le_trans (by norm_num) hx.1,hx.2⟩ 0

end
end IceEntropy.StepProblem
