module

public import IceEntropy.PlaneOrder
public import IceEntropy.PlaneGradientSum

/-! Removing an affine normalization and passing to compact interior tests. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}

open LogCoordinates

variable {F : P → ℝ} {l r t c d : ℝ}

theorem unnormalize (m : Material a b L) (h : Lip a b U) (small : μ Ω < ⊤)
    (eq : ∀ p, F p = L p + c*p.1 + d) :
    FiniteCost F Ω U ∧ energy F Ω U = energy L Ω U +
      c*(∫ p in Ω, PlaneGradient.slope U p ∂μ).1 + μ.real Ω * d := by
  let T := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hs := slope_integrable h m.x.le m.z.le small
  have hc := (T.integrable_comp hs).const_mul c
  have hi : Integrable (cost L U) (μ.restrict Ω) := bounded_energy m h small
  have hd : Integrable (fun _ => d) (μ.restrict Ω) := integrableOn_const small.ne
  have ec : cost F U = fun p => cost L U p + c*T (PlaneGradient.slope U p) + d :=
    funext fun p => eq _
  unfold FiniteCost IntegrableOn energy
  rw [ec]
  refine ⟨(hi.add hc).add hd,?_⟩
  have isum : Integrable (fun p => cost L U p + c*T (PlaneGradient.slope U p)) (μ.restrict Ω) := hi.add hc
  dsimp only
  rw [integral_add isum hd,integral_add hi hc,integral_const_mul,
    T.integral_comp_comm hs,setIntegral_const,smul_eq_mul]
  rfl

theorem Dirichlet.near (m : Material a b L) (hl : l < 0) (hr : 0 < r) (ht : 0 < t)
    (h : Dirichlet a b L (Ico l r ×ˢ Ioo 0 t) U)
    (eq : ∀ p, F p = L p + c*p.1 + d) : PhysicalPatch.Near a b F U := by
  let D := Ico l r ×ˢ Ioo 0 t
  have sl : l < r := hl.trans hr
  refine ⟨min (-l) (min r t),lt_min (neg_pos.mpr hl) (lt_min hr ht),?_⟩
  intro K hk ku kb V lv outside ran
  have small (p : P) (hp : p ∈ K) : p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo 0 t := by
    have he := Metric.mem_ball.mp (kb hp)
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,
      max_lt_iff,abs_lt] at he
    have he₁ := (lt_min_iff.mp (max_lt_iff.mpr ⟨abs_lt.mpr he.1, abs_lt.mpr he.2⟩))
    have he₂ := lt_min_iff.mp he₁.2
    have X := abs_lt.mp (max_lt_iff.mp he₁.1).1
    exact ⟨⟨by linarith [X.1],(abs_lt.mp (max_lt_iff.mp he₂.1).1).2⟩,ku hp,(abs_lt.mp (max_lt_iff.mp he₂.2).2).2⟩
  have sub : K ⊆ D := fun p hp =>
    ⟨Ioo_subset_Ico_self (small p hp).1,(small p hp).2⟩
  have same (p) (hp : p ∉ K) : PlaneGradient.slope V p = PlaneGradient.slope U p := by
    apply slope_eq_of_nhds
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hp] with x hx
    exact outside x hx
  have hv : Lip a b V := by
    apply of_range lv
    filter_upwards [(ae_restrict_iff' open_upper.measurableSet).mp ran] with p hp
    by_cases k : p ∈ K
    · exact hp (ku k)
    · rw [same p k]
      exact h.lip.mem m.x.le m.z.le p
  have bd : EqOn U V (frontier D) := by
    intro p hp
    apply (outside p ?_).symm
    intro hK
    apply hp.2
    have hs := small p hK
    exact mem_interior_iff_mem_nhds.mpr
      (prod_mem_nhds (Ico_mem_nhds hs.1.1 hs.1.2) (Ioo_mem_nhds hs.2.1 hs.2.2))
  have lo := h.2.2 _ ⟨hv,bd⟩ (bounded_energy m hv (box_small l r t))
  unfold D at bd
  rw [box_frontier sl ht] at bd
  have grad := slope_integral_eq h.lip hv m.x.le m.z.le sl ht
    (fun x hx => ⟨bd (.inl ⟨hx,Or.inl rfl⟩),bd (.inl ⟨hx,Or.inr rfl⟩)⟩)
    (fun z hz => ⟨bd (.inr ⟨Or.inl rfl,hz⟩),bd (.inr ⟨Or.inr rfl,hz⟩)⟩)
  obtain ⟨iu,eu⟩ := unnormalize m h.lip (box_small l r t) eq
  obtain ⟨iv,ev⟩ := unnormalize m hv (box_small l r t) eq
  let G := fun p => F (PlaneGradient.slope V p) - F (PlaneGradient.slope U p)
  have off (p : P) (hp : p ∉ D) : G p = 0 := by
    simp only [G,same p (mt (@sub p) hp),sub_self]
  have e : (∫ p in upper, G p ∂μ) = ∫ p in D, G p ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ.restrict upper) off,
      Measure.restrict_restrict_of_subset (show D ⊆ upper from fun _ hp => hp.2.1)]
  change 0 ≤ ∫ p in upper, G p ∂μ
  rw [e]
  change 0 ≤ ∫ p in D, cost F V p - cost F U p ∂μ
  rw [integral_sub iv iu]
  change 0 ≤ energy F (Ico l r ×ˢ Ioo 0 t) V - energy F (Ico l r ×ˢ Ioo 0 t) U
  rw [eu,ev,grad]
  exact sub_nonneg.mpr (add_le_add_left (add_le_add_left lo _) _)

theorem Dirichlet.strip_near (m : Material a b L) (hl : l < 0) (hr : 0 < r)
    (h : Dirichlet a b L (Ico l r ×ˢ Ioi 0) U)
    (eq : ∀ p, F p = L p + c*p.1 + d) : PhysicalPatch.Near a b F U :=
  (h.sub (measurableSet_Ico.prod measurableSet_Ioi)
    (measurableSet_Ico.prod measurableSet_Ioo)
    (Set.prod_mono Subset.rfl Ioo_subset_Ioi_self)).near m hl hr (t := 1) one_pos eq

end
end IceEntropy.PlaneClass
