module

public import IceEntropy.PlaneClass
public import IceEntropy.HeightCompact
public import IceEntropy.WeakPlane
import Mathlib.Topology.Order.IsLUB

/-! Direct method for infinite-height domains. No coercive growth away from a
neighbourhood of the origin is required, only a fixed bound at one point. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}

theorem of_local_bounds (m : Material a b L) (h : Lip a b U) (ms : MeasurableSet Ω)
    {C : ℝ} (bound : ∀ D ⊆ Ω, MeasurableSet D → μ D < ⊤ → energy L D U ≤ C) :
    FiniteCost L Ω U ∧ energy L Ω U ≤ C := by
  let s (n : ℕ) := Ω ∩ Metric.closedBall (0:P) (n:ℝ)
  have hm (n) : MeasurableSet (s n) := ms.inter measurableSet_closedBall
  have hf (n) : μ (s n) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have mo : Monotone s := fun _ _ he =>
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr he))
  have eq : (⋃ n, s n) = Ω := by
    simp only [s, ← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  have bn (n) := bound (s n) inter_subset_left (hm n) (hf n)
  have hi : IntegrableOn (cost L U) (⋃ n, s n) μ := by
    refine ⟨(measurable_cost m h).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (nonnegative m h))).2 ?_⟩
    rw [setLIntegral_iUnion_of_directed _ mo.directed_le]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (bounded_energy m h (hf n))
      (.of_forall (nonnegative m h))]
    exact ENNReal.ofReal_le_ofReal (bn n)
  have ht := tendsto_setIntegral_of_monotone hm mo hi
  rw [eq] at hi ht
  exact ⟨hi,le_of_tendsto ht (.of_forall bn)⟩

theorem energy_indicator (L : P → ℝ) (U : P → ℝ) (ms : MeasurableSet Ω) :
    WeakEnergy.value μ L (PlaneGradient.slope U) (Ω.indicator fun _ => (1:ℝ)) =
      energy L Ω U := by
  unfold WeakEnergy.value energy
  rw [← integral_indicator ms]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  by_cases hp : p ∈ Ω <;> simp [hp,cost]

theorem lower {F : ℕ → P → ℝ} (m : Material a b L) (ms : MeasurableSet Ω)
    (hF : ∀ n, Lip a b (F n)) (h : Lip a b U)
    (lim : TendstoLocallyUniformly F U atTop) (finite : ∀ n, FiniteCost L Ω (F n))
    {C : ℝ} (lc : Tendsto (fun n => energy L Ω (F n)) atTop (𝓝 C)) :
    FiniteCost L Ω U ∧ energy L Ω U ≤ C := by
  have hu n := (hF n).loc m.x.le m.z.le
  have hv := h.loc m.x.le m.z.le
  have hd n : ∀ᵐ p ∂μ, PlaneGradient.slope (F n) p ∈ rect a b :=
    .of_forall ((hF n).mem m.x.le m.z.le)
  have he : ∀ᵐ p ∂μ, PlaneGradient.slope U p ∈ rect a b := .of_forall (h.mem m.x.le m.z.le)
  have wk := WeakPlane.weak_slope hu hv lim hd he
  apply of_local_bounds m h ms
  intro D sub md fd
  have i : Integrable (D.indicator fun _ => (1:ℝ)) μ :=
    (integrable_indicator_iff md).2 (integrableOn_const fd.ne)
  have pos : ∀ᵐ p ∂μ, 0 ≤ D.indicator (fun _ => (1:ℝ)) p :=
    .of_forall fun p => indicator_nonneg (fun _ _ => zero_le_one) _
  refine le_of_forall_pos_le_add fun ε hε => ge_of_tendsto (lc.add_const ε) ?_
  filter_upwards [WeakEnergy.lower (LogLocal.compact_rect a b) m.cont m.convex
    (measurable_slope hv) he (fun n => measurable_slope (hu n)) hd wk i pos hε] with n hn
  rw [energy_indicator _ _ md,energy_indicator _ _ md] at hn
  exact hn.trans (add_le_add_left
    (setIntegral_mono_set (finite n) (.of_forall (nonnegative m (hF n))) (.of_forall sub)) _)

theorem exists_least {A : Set (P → ℝ)} (m : Material a b L) (ms : MeasurableSet Ω)
    (lip : ∀ U ∈ A, Lip a b U) {M : ℝ} (norm : ∀ U ∈ A, |U 0| ≤ M)
    (closed : ∀ F : ℕ → P → ℝ, ∀ U, (∀ n, F n ∈ A) →
      (∀ p, Tendsto (fun n => F n p) atTop (𝓝 (U p))) → U ∈ A)
    (ok : ∃ U ∈ A, FiniteCost L Ω U) : ∃ U, Least L Ω A U := by
  let S := {e : ℝ | ∃ U ∈ A, FiniteCost L Ω U ∧ energy L Ω U = e}
  obtain ⟨V,hV,iV⟩ := ok
  have ne : S.Nonempty := ⟨_,V,hV,iV,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨U,hU,_,rfl⟩
    exact nonnegative_energy m _ (lip U hU)
  obtain ⟨e,_,le,sel⟩ := exists_seq_tendsto_sInf ne bd
  change ∀ n, ∃ U ∈ A, FiniteCost L Ω U ∧ energy L Ω U = e n at sel
  choose F hF iF eq using sel
  obtain ⟨σ,hσ,U,_,lu⟩ := HeightCompact.extract
    (fun n => (lip (F n) (hF n)).lipschitz m.x.le m.z.le) (fun n => norm (F n) (hF n))
  have hU := closed (F ∘ σ) U (fun n => hF _) (fun p =>
    (tendstoLocallyUniformlyOn_univ.mpr lu).tendsto_at (mem_univ p))
  have el : Tendsto (fun n => energy L Ω ((F ∘ σ) n)) atTop (𝓝 (sInf S)) := by
    simp only [Function.comp_apply,eq]
    exact le.comp hσ.tendsto_atTop
  obtain ⟨iU,bU⟩ := lower m ms (fun n => lip _ (hF _)) (lip _ hU) lu (fun n => iF _) el
  exact ⟨U,hU,iU,fun W hW iW => bU.trans (csInf_le bd ⟨W,hW,iW,rfl⟩)⟩

end
end IceEntropy.PlaneClass
