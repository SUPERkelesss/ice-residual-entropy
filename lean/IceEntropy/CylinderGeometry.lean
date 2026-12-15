module

public import IceEntropy.CylinderActions
public import IceEntropy.PlaneFlip
public import IceEntropy.PlaneNear
public import IceEntropy.PlaneAffine
public import IceEntropy.LimitCoordinates
public import IceEntropy.SawtoothOrder

/-! Reflection, scaling comparison, compact tests and affine barriers. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}
variable {w d : ℝ} {f g : ℝ → ℝ}

open CornerScaling LimitCoordinates

def height (U : P → ℝ) : Height := fun x z => U (x,z)

theorem Admits.extend (h : Admits a b w d f U) : LimitCoordinates.extend (height U) = U := by
  funext ⟨x,z⟩
  rcases le_total z 0 with hz|hz
  · simp only [LimitCoordinates.extend,height,max_eq_right hz,h.fixed x,h.base x z hz]
  · simp only [LimitCoordinates.extend,height,max_eq_left hz]

theorem Admits.flip (h : Admits a b w d f U) (t c : ℝ) :
    Admits a b w d (fun x => c - f (t-x)) (PlaneClass.flip t c U) :=
  ⟨h.lip.flip t c, h.per.flip t c,fun x z hz => congrArg (c - ·) (h.base (t-x) z hz)⟩

theorem Cylinder.reflect (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p) (t c : ℝ) :
    Cylinder a b w d (fun x => c - f (t-x)) L (flip t c U) := by
  have u := h.adm
  refine ⟨u.flip t c,(u.per.finite_flip hw m u.lip even t c).mpr h.finite,?_⟩
  intro V (v : Admits a b w d (fun x => c - f (t-x)) V) i
  have v' : Admits a b w d f (flip t c V) := by simpa using v.flip t c
  have f' := (v.per.finite_flip hw m v.lip even t c).mpr i
  have e := h.2.2 _ v' f'
  rw [v.per.energy_flip hw m v.lip even] at e
  rw [u.per.energy_flip hw m u.lip even]
  exact e

theorem Cylinder.symmetric (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p) {t c : ℝ}
    (e : ∀ x, f (t-x) = c - f x) (x z : ℝ) : U (t-x,z) = c - U (x,z) := by
  have s := h.reflect m hw even t c
  have eq : (fun x => c - f (t-x)) = f := by funext x; rw [e,sub_sub_cancel]
  rw [eq] at s
  have r := congrFun (s.unique m hw h) (x,z)
  change c - U (t-x,z) = U (x,z) at r
  linarith

theorem Cylinder.compare_scale (m : Material a b L) (hw : 0 < w)
    (h : Cylinder a b w d f L U) : SawtoothOrder.Comparison (height U) := by
  intro n k hn hk dv le x z _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have s := h.dilate hn'
  have t := h.dilate hk'
  obtain ⟨j,rfl⟩ := dv
  have hj : 0 < j := Nat.pos_of_ne_zero (fun e => by simp [e] at hk)
  have u := s.multiple m (mul_pos hn' hw) hj
  rw [← mul_assoc, ← mul_assoc, mul_comm (j:ℝ) (n:ℝ),← Nat.cast_mul] at u
  refine (t.compare m (mul_pos hk' hw) u ?_) (x,z)
  intro x
  simpa only [height,dilation,zero_div,h.adm.fixed _] using le x

theorem Cylinder.near (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    {F : P → ℝ} {c e : ℝ} (eq : ∀ p, F p = L p + c*p.1 + e) :
    PhysicalPatch.Near a b F (LimitCoordinates.extend (height U)) := by
  rw [h.adm.extend]
  exact (h.dirichlet m hw (-w/2)).strip_near m (by linarith) (by linarith) eq

theorem affine_dirichlet (m : Material a b L) {q : P} (hq : q ∈ rect a b)
    (c : ℝ) {l r t : ℝ} (hl : l < r) (ht : 0 < t) :
    Dirichlet a b L (Ico l r ×ˢ Ioo 0 t) (affine q c) := by
  have u := affine_lip hq c
  refine ⟨⟨u,fun _ _ => rfl⟩,bounded_energy m u (box_small l r t),?_⟩
  intro W hW _
  obtain ⟨v,bd⟩ := hW
  rw [box_frontier hl ht] at bd
  exact affine_min m u v hl ht
    (fun x hx => ⟨bd (.inl ⟨hx,Or.inl rfl⟩),bd (.inl ⟨hx,Or.inr rfl⟩)⟩)
    (fun z hz => ⟨bd (.inr ⟨Or.inl rfl,hz⟩),bd (.inr ⟨Or.inr rfl,hz⟩)⟩)
    (slope_affine q c)

theorem Cylinder.box (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    {l r t : ℝ} (hs : r ≤ l+w) : Dirichlet a b L (Ico l r ×ˢ Ioo 0 t) U :=
  (h.dirichlet m hw l).sub (measurableSet_Ico.prod measurableSet_Ioi)
    (measurableSet_Ico.prod measurableSet_Ioo)
    (Set.prod_mono (Ico_subset_Ico_right hs) Ioo_subset_Ioi_self)

end
end IceEntropy.PlaneClass
