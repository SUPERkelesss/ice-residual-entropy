module

public import IceEntropy.LogFirstVariation
public import IceEntropy.HomogeneousSlope

/-! Derive the angular chart on any closed subinterval from minimality.
The second slope may be restricted to a narrower rectangle, as used
for the interval across zero in the sawtooth problem. -/

@[expose] public section
namespace IceEntropy.HomogeneousChart
open Set MeasureTheory LogGeometry SlabIntegral LogFirstVariation
open AngularDomination AngularCompletion AngularRays AngularPenalty
noncomputable section

variable {u v a b B D R δ : ℝ} {h p q : ℝ → ℝ} {L : P → ℝ} {z : LogGeometry.Field}

def flux (h : ℝ → ℝ) (s : ℝ) := s*deriv h s - h s

def Solves (a b : ℝ) (L : P → ℝ) (h : ℝ → ℝ) : Prop :=
  Minimal a b L (deriv h) (flux h)

def Reserve (u v a b : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ R δ z, LogReserve.Strict u v a b R δ (deriv h) (flux h) z

theorem smaller (hB : B ≤ b) : rect a B ⊆ rect a b :=
  fun _ hx => ⟨hx.1,hx.2.trans hB⟩

theorem convex_rect (a b : ℝ) : Convex ℝ (rect a b) := by
  rw [show rect a b = Icc (-a) a ×ˢ Icc (-b) b by
    ext x; simp only [rect,mem_ofPred_eq,abs_le,mem_prod,mem_Icc]]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

theorem narrow (cost : Cost L a b D) (hB : B ≤ b) : Cost L a B D :=
  ⟨cost.continuous,cost.convex.subset (smaller hB) (convex_rect a B),
    fun x hx y hy => cost.oscillation x (smaller hB hx) y (smaller hB hy)⟩

theorem minimal_congr (opt : Solves a b L h)
    (eq : base p q =ᵐ[μ] base (deriv h) (flux h)) : Minimal a b L p q := by
  intro d hd ok
  obtain ⟨hi,hl⟩ := opt d hd (by
    filter_upwards [eq,ok] with x he hx
    rwa [he] at hx)
  have e : ReserveIntegral.change L weight (base p q) d =ᵐ[μ]
      ReserveIntegral.change L weight (base (deriv h) (flux h)) d := by
    filter_upwards [eq] with x he
    simp only [ReserveIntegral.change,he]
  exact ⟨hi.congr e.symm, by rw [integral_congr_ae e]; exact hl⟩

theorem angular (huv : u < v) (ha : 0 < a) (hb : 0 < B) (hB : B ≤ b)
    (hD : 0 ≤ D) (cost : Cost L a b D) (strict : Strict L (rect a B) u v)
    (hl : LipschitzWith ⟨a,ha.le⟩ h)
    (inside : ∀ s ∈ Icc u v, |h s| < a*|s|+B)
    (he : ∀ᵐ s ∂volume.restrict (Icc u v), |flux h s| ≤ B)
    (hg : ∀ᵐ s : ℝ, |flux h s| ≤ b)
    (opt : Solves a b L h) (hs : Reserve u v a b h) : Angular h u v := by
  classical
  obtain ⟨R,δ,z,hz⟩ := hs
  obtain ⟨md,bd,_⟩ := AngularTrace.derivative hl
  apply AngularDefect.of_profile huv ha hb hD (narrow cost hB) strict hl inside he
  intro p q mp mq bx line ep
  let P' := (Icc u v).piecewise p (deriv h)
  let Q' := (Icc u v).piecewise q (flux h)
  have em : Measurable P' := mp.piecewise measurableSet_Icc md
  have en : Measurable Q' := mq.piecewise measurableSet_Icc
    ((measurable_id.mul md).sub hl.continuous.measurable)
  have eq (s) (hs : s ∈ Icc u v) : P' s = p s ∧ Q' s = q s :=
    ⟨piecewise_eq_of_mem _ _ _ hs,piecewise_eq_of_mem _ _ _ hs⟩
  have eq' : ∀ᵐ s : ℝ, (P' s,Q' s) = (deriv h s,flux h s) := by
    filter_upwards [ae_imp_of_ae_restrict ep] with s hse
    by_cases hin : s ∈ Icc u v
    · rw [(eq s hin).1,(eq s hin).2,← hse hin]
      unfold flux
      rw [← hse hin]
      exact Prod.ext rfl (show q s = s*p s-h s by linarith [line s hin])
    · simp only [P',Q',piecewise_eq_of_notMem _ _ _ hin]
  have e : base P' Q' =ᵐ[μ] base (deriv h) (flux h) :=
    Measure.quasiMeasurePreserving_fst.ae eq'
  have hx : ∀ s ∈ Icc u v, (P' s,Q' s) ∈ rect a b := by
    intro s hi
    rw [(eq s hi).1,(eq s hi).2]
    exact smaller hB (bx s hi)
  have hf : ∀ᵐ s : ℝ, (P' s,Q' s) ∈ rect a b := by
    filter_upwards [eq',hg] with s hs hg'
    rw [hs]
    exact ⟨bd s,hg'⟩
  have hz' : LogReserve.Strict u v a b R δ P' Q' z := by
    refine ⟨hz.size,hz.horizontal,hz.pos,hz.test,?_⟩
    filter_upwards [e,hz.field] with x he hx
    rwa [he]
  obtain ⟨C,hC,H⟩ := estimate huv ha.le hD cost em en hx hf (minimal_congr opt e) hz'
  refine ⟨C,hC,?_⟩
  intro y hy M hm h₁ h₂
  have hy' : admissible u v a b P' Q' y := by
    refine ⟨hy.1,hy.2.1,fun s hi => ?_⟩
    unfold atSlope
    rw [(eq s hi).1,(eq s hi).2]
    exact smaller hB (hy.2.2 s hi)
  refine (H y hy' M hm h₁ h₂).trans (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hi
  simp only [change,atSlope,(eq s hi).1,(eq s hi).2]

end
end IceEntropy.HomogeneousChart
