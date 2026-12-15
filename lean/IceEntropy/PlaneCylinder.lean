module

public import IceEntropy.PlaneStrict
public import IceEntropy.PlaneEquality
public import IceEntropy.PlaneExistence
public import IceEntropy.PlanePeriod

/-! Existence, uniqueness and ordered data on a tilted cylinder.
The prescribed continuation below the domain makes uniqueness global. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}
variable {w d : ℝ} {f g : ℝ → ℝ}

def flatten (U : P → ℝ) (p : P) := U (p.1,max p.2 0)

theorem Lip.flatten (h : Lip a b U) (hb : 0 ≤ b) : Lip a b (PlaneClass.flatten U) :=
  ⟨fun _ _ _ => h.x _ _ _,fun _ _ _ => (h.z _ _ _).trans
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hb)⟩

theorem slope_eq_of_nhds {p : P} (h : U =ᶠ[𝓝 p] V) :
    PlaneGradient.slope U p = PlaneGradient.slope V p := by
  have hx : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hz : Tendsto (fun t => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact Prod.ext (h.comp_tendsto hx).deriv_eq (congrArg Neg.neg (h.comp_tendsto hz).deriv_eq)

theorem cost_flatten (L U : P → ℝ) {p : P} (hp : 0 < p.2) :
    cost L (flatten U) p = cost L U p := by
  apply congrArg L
  apply slope_eq_of_nhds
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  exact congrArg U (Prod.ext rfl (max_eq_left (le_of_lt hx)))

structure Admits (a b w d : ℝ) (f : ℝ → ℝ) (U : P → ℝ) : Prop where
  lip : Lip a b U
  per : Period w d U
  base : ∀ x z, z ≤ 0 → U (x,z) = f x

def Cylinder (a b w d : ℝ) (f : ℝ → ℝ) (L U : P → ℝ) :=
  Least L (cell w) {W | Admits a b w d f W} U

theorem Admits.fixed (h : Admits a b w d f U) : Fixed f U :=
  fun x => h.base x 0 le_rfl

theorem Admits.mid (h : Admits a b w d f U) (g : Admits a b w d f V) :
    Admits a b w d f (fun p => (U p + V p)/2) := by
  refine ⟨h.lip.mid g.lip,?_,?_⟩
  · intro x z
    dsimp only
    rw [h.per x z,g.per x z]
    ring
  · intro x z hz
    rw [h.base x z hz,g.base x z hz]
    ring

theorem Admits.min (h : Admits a b w d f U) (k : Admits a b w d g V) (le : f ≤ g) :
    Admits a b w d f (U ⊓ V) := by
  refine ⟨h.lip.min k.lip,?_,?_⟩
  · intro x z
    exact (congrArg₂ (fun r s : ℝ => Min.min r s) (h.per x z) (k.per x z)).trans (min_add_add_right _ _ _)
  · intro x z hz
    exact (congrArg₂ (fun r s : ℝ => Min.min r s) (h.base x z hz) (k.base x z hz)).trans (min_eq_left (le _))

theorem Admits.max (h : Admits a b w d f U) (k : Admits a b w d g V) (le : f ≤ g) :
    Admits a b w d g (U ⊔ V) := by
  refine ⟨h.lip.max k.lip,?_,?_⟩
  · intro x z
    exact (congrArg₂ (fun r s : ℝ => Max.max r s) (h.per x z) (k.per x z)).trans (max_add_add_right _ _ _)
  · intro x z hz
    exact (congrArg₂ (fun r s : ℝ => Max.max r s) (h.base x z hz) (k.base x z hz)).trans (max_eq_right (le _))

theorem Cylinder.adm (h : Cylinder a b w d f L U) : Admits a b w d f U := h.1
theorem Cylinder.finite (h : Cylinder a b w d f L U) : FiniteCost L (cell w) U := h.2.1

theorem Cylinder.exists_of (m : Material a b L) (hu : Lip a b U)
    (hp : Period w d U) (hf : Fixed f U) (hi : FiniteCost L (cell w) U) :
    ∃ V, Cylinder a b w d f L V := by
  apply exists_least (A := {W | Admits a b w d f W}) m (cell_measurable w)
    (fun _ (h : Admits _ _ _ _ _ _) => h.lip) (M := |f 0|)
  · intro W hw
    change Admits _ _ _ _ _ _ at hw
    exact le_of_eq (congrArg abs (hw.fixed 0))
  · intro F V h l
    change ∀ n, Admits _ _ _ _ _ _ at h
    refine ⟨Lip.limit (fun n => (h n).lip) l,?_,?_⟩
    · intro x z
      exact tendsto_nhds_unique_of_eventuallyEq (l (x+w,z)) ((l (x,z)).add_const d)
        (.of_forall fun n => (h n).per x z)
    · intro x z hz
      exact tendsto_nhds_unique_of_eventuallyEq (l (x,z)) tendsto_const_nhds
        (.of_forall fun n => (h n).base x z hz)
  · refine ⟨flatten U,⟨hu.flatten m.z.le,fun x z => hp x _,fun x z hz => ?_⟩,?_⟩
    · simpa only [flatten,max_eq_right hz] using hf x
    · exact IntegrableOn.congr_fun hi (fun p hp => (cost_flatten L U hp.2).symm)
        (cell_measurable w)

theorem Cylinder.on_shift (m : Material a b L) (hw : 0 < w) (h : Cylinder a b w d f L U)
    (x : ℝ) : Least L (Ico x (x+w) ×ˢ Ioi 0) {W | Admits a b w d f W} U := by
  have u := h.adm
  refine ⟨u,(u.per.finite_shift hw m u.lip x).mpr h.finite,?_⟩
  intro W (v : Admits a b w d f W) i
  rw [u.per.energy_shift_eq hw m u.lip x,v.per.energy_shift_eq hw m v.lip x]
  exact h.2.2 W v ((v.per.finite_shift hw m v.lip x).mp i)

theorem Cylinder.unique (m : Material a b L) (hw : 0 < w)
    (h : Cylinder a b w d f L U) (k : Cylinder a b w d f L V) : U = V := by
  have u := h.adm
  have v := k.adm
  funext ⟨x,z⟩
  rcases le_total z 0 with hz|hz
  · exact (u.base x z hz).trans (v.base x z hz).symm
  have sl := least_vertical m (h.on_shift m hw x) (k.on_shift m hw x) u.lip v.lip (u.mid v)
  exact eq_on_strip u.lip v.lip m.x.le m.z.le (lt_add_of_pos_right x hw)
    (fun t _ => (u.fixed t).trans (v.fixed t).symm) sl x ⟨le_rfl,le_add_of_nonneg_right hw.le⟩ z hz

theorem Cylinder.compare (m : Material a b L) (hw : 0 < w)
    (h : Cylinder a b w d f L U) (k : Cylinder a b w d g L V) (le : f ≤ g) : U ≤ V := by
  have u := h.adm
  have v := k.adm
  have eq := (least_lattice m h k u.lip v.lip (u.min v le) (u.max v le)).1
  exact le_of_inf_eq (Cylinder.unique m hw h eq).symm

end
end IceEntropy.PlaneClass
