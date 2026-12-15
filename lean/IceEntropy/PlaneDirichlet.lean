module

public import IceEntropy.PlaneCylinder
public import IceEntropy.PlaneExtend
public import IceEntropy.PlanePaste

/-! Dirichlet principle on subdomains, including an unbounded strip. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}
variable {w d : ℝ} {f g : ℝ → ℝ}

def boundary (a b : ℝ) (Ω : Set P) (U : P → ℝ) : Set (P → ℝ) :=
  {V | Lip a b V ∧ EqOn U V (frontier Ω)}

def Dirichlet (a b : ℝ) (L : P → ℝ) (Ω : Set P) (U : P → ℝ) :=
  Least L Ω (boundary a b Ω U) U

theorem Dirichlet.lip (h : Dirichlet a b L Ω U) : Lip a b U := h.1.1
theorem Dirichlet.finite (h : Dirichlet a b L Ω U) : FiniteCost L Ω U := h.2.1

theorem equal_cost (hu : Lip a b U) (hv : Lip a b V) (ms : MeasurableSet Ω)
    (he : EqOn U V Ω) (L : P → ℝ) :
    cost L U =ᵐ[μ.restrict Ω] cost L V := by
  filter_upwards [ae_restrict_of_ae (cost_eq_contact L hu hv),ae_restrict_mem ms] with p hp hi
  exact hp (he hi)

theorem Dirichlet.sub {D : Set P} (h : Dirichlet a b L Ω U)
    (mo : MeasurableSet Ω) (md : MeasurableSet D) (sub : D ⊆ Ω) :
    Dirichlet a b L D U := by
  have u := h.lip
  have i := h.finite
  refine ⟨⟨u,fun _ _ => rfl⟩,IntegrableOn.mono_set i sub,?_⟩
  intro V hV j
  obtain ⟨v,eq⟩ := hV
  let W := glue D U V
  have w : Lip a b W := u.glue v eq
  have left : EqOn V W D := fun p hp => (glue_of_mem hp).symm
  have right : EqOn U W (Ω \ D) := fun p hp => (glue_of_notMem hp.2).symm
  have bd : EqOn U W (frontier Ω) := by
    intro p hp
    by_cases hi : p ∈ D
    · exact (eq ⟨subset_closure hi,fun hx => hp.2 (interior_mono sub hx)⟩).trans (left hi)
    · exact (glue_of_notMem hi).symm
  have l := equal_cost v w md left L
  have r := equal_cost u w (mo.diff md) right L
  have iw : FiniteCost L Ω W := by
    have a₁ : IntegrableOn (cost L W) D μ := Integrable.congr j l
    have a₂ : IntegrableOn (cost L W) (Ω \ D) μ :=
      Integrable.congr (IntegrableOn.mono_set i sdiff_subset) r
    exact (a₁.union a₂).mono_set fun x hx => by
      by_cases hd : x ∈ D
      · exact .inl hd
      · exact .inr ⟨hx,hd⟩
  have ew : energy L Ω U ≤ energy L Ω W := h.2.2 W ⟨w,bd⟩ iw
  have ed := integral_congr_ae r
  rw [setIntegral_sdiff md i sub,setIntegral_sdiff md iw sub] at ed
  unfold energy at *
  rw [integral_congr_ae l]
  linarith

theorem Cylinder.dirichlet (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    (l : ℝ) : Dirichlet a b L (Ico l (l+w) ×ˢ Ioi 0) U := by
  have hs := h.on_shift m hw l
  have hl : l < l+w := lt_add_of_pos_right _ hw
  have u := h.adm
  refine ⟨⟨u.lip,fun _ _ => rfl⟩,hs.2.1,?_⟩
  intro V hV iV
  obtain ⟨v,eq⟩ := hV
  rw [frontier_prod_eq,frontier_Ico hl,frontier_Ioi,closure_Ico hl.ne,closure_Ioi] at eq
  have side (z : ℝ) (hz : 0 ≤ z) :
      V (l+w,z) = V (l,z) + d := by
    have e₁ : U (l,z) = V (l,z) := eq (.inr ⟨Or.inl rfl,hz⟩)
    have e₂ : U (l+w,z) = V (l+w,z) := eq (.inr ⟨Or.inr rfl,hz⟩)
    rw [← e₁,← e₂,u.per l z]
  have g := v.flatten m.z.le
  obtain ⟨W,hw',pw,ew⟩ := exists_periodic (l := l) (d := d) hw (flatten V)
    (fun x _ y _ => g.x x y) (fun x _ => g.z x) (fun z => side _ (le_max_right _ _))
  have bw : ∀ x z, z ≤ 0 → W (x,z) = f x := by
    have pe : Period w d (fun p => W (p.1,min p.2 0)) := fun x z => pw x _
    have pu : Period w d (fun p => U (p.1,min p.2 0)) := fun x z => u.per x _
    have e : (fun p : P => W (p.1,min p.2 0)) = (fun p : P => U (p.1,min p.2 0)) := by
      apply pe.eq_of_Ico pu hw (l := l)
      intro x hx z
      have hx' := Ico_subset_Icc_self hx
      have base : U (x,0) = V (x,0) := eq (.inl ⟨hx',rfl⟩)
      dsimp only
      rw [ew x hx',flatten,max_eq_right (min_le_right _ _),← base,u.fixed,
        u.base _ _ (min_le_right _ _)]
    intro x z hz
    have ev := congrFun e (x,z)
    simpa only [min_eq_left hz,u.base x z hz] using ev
  have eq' : EqOn V W (Ico l (l+w) ×ˢ Ioi 0) := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    rw [ew x (Ico_subset_Icc_self hx) z]
    simp [flatten,max_eq_left (le_of_lt hz)]
  have ec := equal_cost v hw' (measurableSet_Ico.prod measurableSet_Ioi) eq' L
  refine (hs.2.2 _ ⟨hw',pw,bw⟩ (Integrable.congr iV ec)).trans_eq ?_
  exact integral_congr_ae ec.symm

end
end IceEntropy.PlaneClass
