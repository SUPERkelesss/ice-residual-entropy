module

public import IceEntropy.PlaneCylinder
public import IceEntropy.PlaneCompetitor
public import IceEntropy.PlaneShift
public import IceEntropy.PlaneScale

/-! Transformations of a tilted Dirichlet minimizer and reduction to a common period. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}
variable {w d : ℝ} {f g : ℝ → ℝ}

theorem Cylinder.solve {B : ℝ} (m : Material a b L) (hw : 0 < w)
    (hB : |B| ≤ a) (hL : L (B,0) = 0) (hp : ∀ x, f (x+w) = f x + B*w)
    (hf : ∀ x y, |f x-f y| ≤ a*|x-y|) : ∃ U, Cylinder a b w (B*w) f L U := by
  obtain ⟨U,hu,hp,hf,hi⟩ := exists_competitor m hw hB hL hp hf
  exact Cylinder.exists_of m hu hp hf hi

theorem Admits.shift (h : Admits a b w d f U) (t c : ℝ) :
    Admits a b w d (fun x => f (x+t)+c) (PlaneClass.shift t c U) :=
  ⟨h.lip.shift t c,h.per.shift t c,fun x z hz => congrArg (· + c) (h.base (x+t) z hz)⟩

theorem Cylinder.translate (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    (t c : ℝ) : Cylinder a b w d (fun x => f (x+t)+c) L (shift t c U) := by
  have u := h.adm
  refine ⟨u.shift t c,(u.per.finite_translate hw m u.lip t c).mpr h.finite,?_⟩
  intro V (v : Admits a b w d (fun x => f (x+t)+c) V) i
  have v' : Admits a b w d f (shift (-t) (-c) V) := by
    simpa using v.shift (-t) (-c)
  have f' := (v.per.finite_translate hw m v.lip (-t) (-c)).mpr i
  have e := h.2.2 _ v' f'
  rw [v.per.energy_translate hw m v.lip] at e
  rw [u.per.energy_translate hw m u.lip]
  exact e

theorem Cylinder.increments (m : Material a b L) (hw : 0 < w)
    (h : Cylinder a b w d f L U) {s : ℝ}
    (hf : ∀ x y, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ (y-x)*s)
    (x y z : ℝ) (hxy : x ≤ y) :
    0 ≤ U (y,z) - U (x,z) ∧ U (y,z) - U (x,z) ≤ (y-x)*s := by
  have l := h.translate m hw (y-x) 0
  have r := h.translate m hw 0 ((y-x)*s)
  have lo : f ≤ fun u => f (u+(y-x)) + 0 := by
    intro t
    simpa using sub_nonneg.mp (hf t (t+(y-x)) (by linarith)).1
  have hi : (fun u => f (u+(y-x)) + 0) ≤ fun u => f (u+0) + (y-x)*s := by
    intro t
    simpa [add_comm] using sub_le_iff_le_add.mp (hf t (t+(y-x)) (by linarith)).2
  have h₁ := (h.compare m hw l lo) (x,z)
  have h₂ := (l.compare m hw r hi) (x,z)
  simp only [shift,add_sub_cancel,add_zero] at h₁ h₂
  constructor <;> linarith

theorem Admits.scale {r : ℝ} (h : Admits a b w d f U) (hr : 0 < r) :
    Admits a b (r*w) (r*d) (fun x => r*f (x/r)) (PlaneClass.scale r U) :=
  ⟨h.lip.scale hr,h.per.scale hr, fun x z hz =>
    congrArg (r * ·) (h.base (x/r) (z/r) (div_nonpos_of_nonpos_of_nonneg hz hr.le))⟩

theorem Cylinder.dilate {r : ℝ} (hr : 0 < r) (h : Cylinder a b w d f L U) :
    Cylinder a b (r*w) (r*d) (fun x => r*f (x/r)) L (scale r U) := by
  refine ⟨h.adm.scale hr,(finite_scale hr L U w).mpr h.finite,?_⟩
  intro V (v : Admits a b (r*w) (r*d) (fun x => r*f (x/r)) V) i
  have ri := inv_pos.mpr hr
  have v' : Admits a b w d f (scale r⁻¹ V) := by
    simpa [hr.ne',inv_mul_cancel_left₀,div_eq_mul_inv] using v.scale ri
  have hi := (finite_scale ri L V (r*w)).mpr i
  rw [inv_mul_cancel_left₀ hr.ne'] at hi
  have e := h.2.2 _ v' hi
  rw [energy_scale hr]
  have ee := energy_scale ri L V (r*w)
  rw [inv_mul_cancel_left₀ hr.ne'] at ee
  rw [ee] at e
  rw [inv_pow,← div_eq_inv_mul] at e
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity : 0 < r^2)).mp e)

theorem Period.of_admits (h : Admits a b w d f U) (x : ℝ) : f (x+w) = f x+d := by
  rw [← h.fixed _, ← h.fixed _,h.per x 0]

theorem Cylinder.multiple (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    {n : ℕ} (hn : 0 < n) : Cylinder a b (n*w) (n*d) f L U := by
  have u := h.adm
  have i := (u.per.finite_multiple hw m u.lip hn).mpr h.finite
  obtain ⟨V,v⟩ := Cylinder.exists_of m u.lip (u.per.multiple n) u.fixed i
  have hw' : (0:ℝ) < n*w := by positivity
  have tr := v.translate m hw' w (-d)
  have eqf : (fun x => f (x+w) + -d) = f := by
    funext x
    rw [Period.of_admits u x, add_neg_cancel_right]
  rw [eqf] at tr
  have e := tr.unique m hw' v
  have pv : Period w d V := by
    intro x z
    exact sub_eq_iff_eq_add.mp (show V (x+w,z) - d = V (x,z) from congrFun e (x,z))
  have j := (pv.finite_multiple hw m v.adm.lip hn).mp v.finite
  have lo := h.2.2 _ (show Admits a b w d f V from ⟨v.adm.lip,pv,v.adm.base⟩) j
  refine ⟨⟨u.lip,u.per.multiple n,u.base⟩,i,?_⟩
  intro W hW iW
  refine le_trans ?_ (v.2.2 W hW iW)
  rw [u.per.energy_multiple hw m u.lip hn h.finite,pv.energy_multiple hw m v.adm.lip hn j]
  exact mul_le_mul_of_nonneg_left lo (by positivity)

end
end IceEntropy.PlaneClass
