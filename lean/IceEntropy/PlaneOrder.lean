module

public import IceEntropy.PlaneDirichlet

/-! Comparison on a strip or a rectangle. Only the second component of a
slope needs to be strictly penalized. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}

variable {l r t : ℝ}

theorem strip_frontier (hl : l < r) :
    frontier (Ico l r ×ˢ Ioi (0:ℝ)) =
      Icc l r ×ˢ {0} ∪ {l,r} ×ˢ Ici (0:ℝ) := by
  rw [frontier_prod_eq,frontier_Ico hl,frontier_Ioi,closure_Ico hl.ne,closure_Ioi]

theorem box_frontier (hl : l < r) (ht : 0 < t) :
    frontier (Ico l r ×ˢ Ioo 0 t) =
      Icc l r ×ˢ {0,t} ∪ {l,r} ×ˢ Icc 0 t := by
  rw [frontier_prod_eq,frontier_Ico hl,frontier_Ioo ht,closure_Ico hl.ne,closure_Ioo ht.ne]

theorem box_small (l r t : ℝ) : μ (Ico l r ×ˢ Ioo 0 t) < ⊤ :=
  (measure_mono (Set.prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem Dirichlet.min_vertical (m : Material a b L)
    (h : Dirichlet a b L Ω U) (k : Dirichlet a b L Ω V)
    (e : ∀ p ∈ frontier Ω, U p ≤ V p) :
    ∀ᵐ p ∂μ.restrict Ω, (PlaneGradient.slope U p).2 = (PlaneGradient.slope (U ⊓ V) p).2 := by
  have u := h.lip
  have v := k.lip
  have hmin : U ⊓ V ∈ boundary a b Ω U :=
    ⟨u.min v,fun p hp => (min_eq_left (e p hp)).symm⟩
  have hmax : U ⊔ V ∈ boundary a b Ω V :=
    ⟨u.max v,fun p hp => (max_eq_right (e p hp)).symm⟩
  have lt := (least_lattice m h k u v hmin hmax).1
  apply least_vertical m h lt u (u.min v)
  refine ⟨u.mid (u.min v),?_⟩
  intro p hp
  dsimp only
  rw [← hmin.2 hp]
  ring

theorem Dirichlet.strip_compare (m : Material a b L) (hl : l < r)
    (h : Dirichlet a b L (Ico l r ×ˢ Ioi 0) U)
    (k : Dirichlet a b L (Ico l r ×ˢ Ioi 0) V)
    (bot : ∀ x ∈ Icc l r, U (x,0) ≤ V (x,0))
    (sides : ∀ z, 0 ≤ z → U (l,z) ≤ V (l,z) ∧ U (r,z) ≤ V (r,z)) :
    ∀ x ∈ Icc l r, ∀ z, 0 ≤ z → U (x,z) ≤ V (x,z) := by
  have e : ∀ p ∈ frontier (Ico l r ×ˢ Ioi (0:ℝ)), U p ≤ V p := by
    rw [strip_frontier hl]
    rintro ⟨x,z⟩ (⟨hx,hz⟩ | ⟨hx,hz⟩)
    · change z = 0 at hz
      exact hz.symm ▸ bot x hx
    · change x = l ∨ x = r at hx
      rcases hx with rfl|rfl
      · exact (sides z hz).1
      · exact (sides z hz).2
  have eq := eq_on_strip h.lip (h.lip.min k.lip) m.x.le m.z.le hl
    (fun x hx => (min_eq_left (bot x (Ico_subset_Icc_self hx))).symm)
    (h.min_vertical m k e)
  exact fun x hx z hz => (eq x hx z hz).trans_le (min_le_right _ _)

theorem Dirichlet.box_compare (m : Material a b L) (hl : l < r) (ht : 0 < t)
    (h : Dirichlet a b L (Ico l r ×ˢ Ioo 0 t) U)
    (k : Dirichlet a b L (Ico l r ×ˢ Ioo 0 t) V)
    (bot : ∀ x ∈ Icc l r, U (x,0) ≤ V (x,0))
    (top : ∀ x ∈ Icc l r, U (x,t) ≤ V (x,t))
    (left : ∀ z ∈ Icc 0 t, U (l,z) ≤ V (l,z))
    (right : ∀ z ∈ Icc 0 t, U (r,z) ≤ V (r,z)) :
    ∀ x ∈ Icc l r, ∀ z ∈ Icc 0 t, U (x,z) ≤ V (x,z) := by
  have e : ∀ p ∈ frontier (Ico l r ×ˢ Ioo 0 t), U p ≤ V p := by
    rw [box_frontier hl ht]
    rintro ⟨x,z⟩ (⟨hx,hz⟩ | ⟨hx,hz⟩)
    · change z = 0 ∨ z = t at hz
      rcases hz with rfl|rfl
      · exact bot x hx
      · exact top x hx
    · change x = l ∨ x = r at hx
      rcases hx with rfl|rfl
      · exact left z hz
      · exact right z hz
  have eq := eq_on_rectangle h.lip (h.lip.min k.lip) m.x.le m.z.le hl
    (fun x hx => (min_eq_left (bot x (Ico_subset_Icc_self hx))).symm)
    (h.min_vertical m k e)
  exact fun x hx z hz => (eq x hx z hz).trans_le (min_le_right _ _)

end
end IceEntropy.PlaneClass
