module

public import IceEntropy.PhysicalPatch
public import IceEntropy.LogConvergence
public import IceEntropy.LogRamp
public import IceEntropy.HomogeneousChart
public import IceEntropy.LimitCoordinates

/-! Compact physical comparisons near one bottom point imply the
logarithmic Euler comparison for its homogeneous blow-up. Either order
of the dilates is allowed. No convergence of gradients is assumed. -/

@[expose] public section
namespace IceEntropy.PlanarBlowup
open Real Set Filter Topology MeasureTheory LogGeometry LogCoordinates LogScale LogRamp
open CornerScaling AngularDomination LimitCoordinates HomogeneousChart
noncomputable section

variable {H U : Height} {a b D : ℝ} {L : P → ℝ}

def factor (n : ℕ) := log (Nat.factorial n : ℝ)

theorem grows : Tendsto factor atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)

theorem value (H : Height) (n : ℕ) (p : P) :
    scale (factor n) (extend H ∘ toPlane) p =
    dilation H (Nat.factorial n) (p.1*exp p.2) (exp p.2) := by
  have pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [scale,factor,exp_log pos,Function.comp_apply,toPlane,LogTranslate.shift,
    LimitCoordinates.extend,dilation,exp_sub,max_eq_left (div_pos (exp_pos p.2) pos).le,
    ← mul_div_assoc]

theorem direction (ho : Decreasing H ∨ Decreasing (-H)) (x z : ℝ) (hz : 0 ≤ z) :
    Antitone (fun n : ℕ => dilation H n.factorial x z) ∨
    Monotone (fun n : ℕ => dilation H n.factorial x z) := by
  rcases ho with h|h
  · exact .inl fun i j hij => h x z hz _ _ (Nat.factorial_pos _) (Nat.factorial_pos _)
      (Nat.factorial_dvd_factorial hij)
  · right
    intro i j hij
    have ht := h x z hz _ _ (Nat.factorial_pos _) (Nat.factorial_pos _)
      (Nat.factorial_dvd_factorial hij)
    simpa only [dilation,Pi.neg_apply,mul_neg,neg_le_neg_iff] using ht

theorem uniform (lh : LocallyLipschitz (extend H)) (ho : Decreasing H ∨ Decreasing (-H))
    (hc : Converges H U) (cl : Continuous (fun s => U s 1))
    (hom : ∀ x z, 0 < z → U x z = z * U (x/z) 1) :
    TendstoLocallyUniformly (fun n => scale (factor n) (extend H ∘ toPlane))
      (lift (fun s => U s 1)) atTop := by
  refine LogConvergence.locally_uniform
    (fun n => (lip (factor n) (lh.comp toPlane_lip)).continuous)
    (continuous_snd.rexp.mul (cl.comp continuous_fst)) ?_ ?_
  · intro x
    simp only [value,lift]
    have e := hc (x.1*exp x.2) (exp x.2) (exp_pos _).le
    rw [hom _ _ (exp_pos _),mul_div_cancel_right₀ _ (exp_pos _).ne'] at e
    exact e
  · intro x
    simp only [value]
    exact direction ho _ _ (exp_pos _).le

theorem solves (ha : 0 < a) (hb : 0 < b) (cost : Cost L a b D)
    (bounds : Bounds a b H) (opt : PhysicalPatch.Near a b L (extend H))
    (ho : Decreasing H ∨ Decreasing (-H)) (hc : Converges H U)
    (hom : ∀ x z, 0 < z → U x z = z * U (x/z) 1) :
    LipschitzWith ⟨a,ha.le⟩ (fun s => U s 1) ∧
    (∀ᵐ s : ℝ, |flux (fun t => U t 1) s| ≤ b) ∧
    Solves a b L (fun s => U s 1) := by
  let h := fun x => U x 1
  have lh := bounds.local_lip ha.le hb.le
  have rng : PhysicalPatch.Range a b (extend H) :=
    .of_forall (bounds.range ha.le hb.le)
  have bs := bounds.limit hc
  have hl := bs.lip ha.le
  have hg : ∀ᵐ s : ℝ, |flux h s| ≤ b :=
    HomogeneousSlope.ae_bound hl hom (fun x z hz => bs.2 x z 1 hz.le zero_le_one)
  have md := measurable_deriv h
  have mq : Measurable (flux h) := (measurable_id.mul md).sub hl.continuous.measurable
  have mem : ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ rect a b :=
    hg.mono fun x hx => ⟨(AngularTrace.derivative hl).2.1 x,hx⟩
  have adm : LogLocal.Admissible a b (lift h) (base (deriv h) (flux h)) :=
    ⟨lift_lip hl,(md.comp measurable_fst).prodMk (mq.comp measurable_fst),
      lift_gradient hl,Measure.quasiMeasurePreserving_fst.ae mem⟩
  exact ⟨hl,hg,LogStability.stable cost (fun n =>
    admissible (factor n) (PhysicalPatch.admissible lh rng)) adm
    (uniform lh ho hc hl.continuous hom) (PhysicalPatch.expanding lh opt grows)⟩

end
end IceEntropy.PlanarBlowup
