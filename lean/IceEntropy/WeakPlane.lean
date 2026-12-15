module

public import IceEntropy.PlaneGradient
public import IceEntropy.WeakEnergy
public import IceEntropy.WeakTests
public import IceEntropy.LogPartial
import IceEntropy.LogWeak
import Mathlib.Tactic.Ring

/-! Weak convergence of physical gradients under locally uniform convergence
and uniform coordinate bounds. The second coordinate is minus the vertical slope. -/

@[expose] public section
namespace IceEntropy.WeakPlane
open LogGeometry PlaneGradient SlabIntegral AngularDomination Filter Topology MeasureTheory
noncomputable section

variable {U : ℕ → P → ℝ} {V φ : P → ℝ} {d : ℕ → LogGeometry.Field}
    {e : LogGeometry.Field} {a b : ℝ}

theorem smooth (hu : ∀ n, LocallyLipschitz (U n)) (hv : LocallyLipschitz V)
    (lim : TendstoLocallyUniformly U V atTop) (hd : ∀ n, Grad (U n) (d n))
    (he : Grad V e) (l : P →L[ℝ] ℝ) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ x * l (d n x) ∂μ) atTop (𝓝 (∫ x, φ x * l (e x) ∂μ)) := by
  let v : P := (l (1,0), -l (0,1))
  have parts (W : P → ℝ) (f : LogGeometry.Field) (hw : LocallyLipschitz W)
      (hf : Grad W f) :
      (∫ x, φ x * l (f x) ∂μ) = -(∫ x, lineDeriv ℝ φ x v * W x ∂μ) := by
    rw [← (LogPartial.direction hw hc hs v).2.2]
    apply integral_congr_ae
    filter_upwards [hf,LogMin.ae_diff hw] with x hx hx'
    have h1 : fderiv ℝ W x (1,0) = (f x).1 := by
      rw [← hx'.lineDeriv_eq_fderiv, LogPartial.first_eq, hx.1.deriv]
    have h2 : fderiv ℝ W x (0,1) = -(f x).2 := by
      rw [← hx'.lineDeriv_eq_fderiv, LogPartial.second_eq, hx.2.deriv]
    have lin (y : P) : l y = y.1 * l (1,0) + y.2 * l (0,1) := by
      have hy : y = y.1 • ((1,0) : P) + y.2 • ((0,1) : P) := by ext <;> simp
      exact (congrArg l hy).trans (by rw [map_add,map_smul,map_smul]; rfl)
    have hv' : v = l (1,0) • ((1,0):P) + (-l (0,1)) • ((0,1):P) := by ext <;> simp [v]
    rw [lin (f x), hx'.lineDeriv_eq_fderiv, hv', map_add, map_smul, map_smul, h1, h2,
      smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [fun n => parts (U n) (d n) (hu n) (hd n), parts V e hv he]
  apply Tendsto.neg
  simp_rw [(hc.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  apply LogWeak.compact_test (fun n => (hu n).continuous) hv.continuous lim
  · exact (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  · let ev : StrongDual ℝ P → ℝ := fun L => L v
    change HasCompactSupport (ev ∘ fderiv ℝ φ)
    exact (hs.fderiv ℝ).comp_left rfl

theorem weak (hu : ∀ n, LocallyLipschitz (U n)) (hv : LocallyLipschitz V)
    (lim : TendstoLocallyUniformly U V atTop) (hd : ∀ n, Grad (U n) (d n))
    (he : Grad V e) (md : ∀ n, Measurable (d n)) (me : Measurable e)
    (bd : ∀ n, ∀ᵐ x ∂μ, d n x ∈ rect a b) (be : ∀ᵐ x ∂μ, e x ∈ rect a b) :
    WeakEnergy.Weak μ d e := by
  intro l φ hφ
  have bound {x : P} (hx : x ∈ rect a b) : |l x| ≤ ‖l‖ * max a b := by
    rw [← Real.norm_eq_abs]
    apply (l.le_opNorm x).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le_max hx.1 hx.2
  exact WeakTests.extend (f := fun n x => l (d n x)) (g := fun x => l (e x))
    (fun n => l.continuous.measurable.comp (md n)) (l.continuous.measurable.comp me)
    (fun n => (bd n).mono fun _ hx => bound hx) (be.mono fun _ hx => bound hx)
    (fun _ hc hs => smooth hu hv lim hd he l hc hs) φ hφ

theorem weak_slope (hu : ∀ n, LocallyLipschitz (U n)) (hv : LocallyLipschitz V)
    (lim : TendstoLocallyUniformly U V atTop)
    (bd : ∀ n, ∀ᵐ x ∂μ, PlaneGradient.slope (U n) x ∈ rect a b)
    (be : ∀ᵐ x ∂μ, PlaneGradient.slope V x ∈ rect a b) :
    WeakEnergy.Weak μ (fun n => PlaneGradient.slope (U n)) (PlaneGradient.slope V) :=
  weak hu hv lim (fun n => grad_slope (hu n)) (grad_slope hv)
    (fun n => measurable_slope (hu n)) (measurable_slope hv) bd be

end
end IceEntropy.WeakPlane
