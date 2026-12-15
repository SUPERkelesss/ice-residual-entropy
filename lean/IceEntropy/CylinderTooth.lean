module

public import IceEntropy.CylinderGeometry
public import IceEntropy.SawtoothInsert
public import IceEntropy.DensityParity
public import IceEntropy.PlaneSupport
public import IceEntropy.PhysicalCorners

/-! The unmodified tooth is an actual Dirichlet minimizer for the projected
bulk density, with no chart, comparison, or asymptotic hypotheses. -/

@[expose] public section
namespace IceEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}
open CornerScaling InsertedPlane SawtoothOrder DerivedDensities
open AngularRays
variable {C : SquareCost.Cost} {R : ℝ → ℝ → ℝ} {F M : P → ℝ}
  {B S c τ : ℝ} {f : ℝ → ℝ}

theorem supported_F (hc : Bulk C S) (hd : Data C R F M) (hB : 0 < B) (hC : B < 1/2) :
    ∃ c, Material (1/2) 1 (anchor F B c) := by
  obtain ⟨_,_,cost⟩ := hd.costF
  exact anchor_material (by norm_num) one_pos (by rwa [abs_of_pos hB]) cost.continuous
    cost.convex (f_even hc hd) (fun p hp q hq ne => hd.strictF p hp q hq
      (fun e => ne (congrArg Prod.snd e)) (.inl ne))

theorem solve_slopes (m : Material (1/2) 1 (anchor F B c)) (hB : 0 < B) (hC : B < 1/2)
    (hp : ∀ x, f (x+1) = f x + B) (hf : Slopes f) :
    ∃ U, Cylinder (1/2) 1 1 B f (anchor F B c) U := by
  have hL : anchor F B c (B,0) = 0 := by simp [anchor]
  have e := Cylinder.solve m one_pos (by rw [abs_of_pos hB]; exact hC.le)
    hL (f := f) (by simpa only [mul_one] using hp)
  simp only [mul_one] at e
  apply e
  intro x y
  have l := (ProfileBounds.lipschitz hf).dist_le_mul x y
  simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using l

theorem Cylinder.slopes (m : Material (1/2) 1 L)
    (h : Cylinder (1/2) 1 1 B f L U) (hf : Slopes f) (z : ℝ) :
    Slopes (fun x => U (x,z)) := by
  have k : ∀ x y, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ (y-x)*(1/2) := by
    intro x y he
    simpa only [mul_one_div] using hf x y he
  intro x y he
  simpa only [mul_one_div] using h.increments m one_pos k x y z he

theorem Cylinder.midpoints (m : Material (1/2) 1 L)
    (even : ∀ p ∈ rect (1/2) 1, L (p.1,-p.2) = L p)
    (hB : 0 < B) (hC : B < 1/2) (h : Cylinder (1/2) 1 1 B (bottom B) L U) :
    Midpoints (height U) B := by
  intro z _
  have e := h.symmetric m one_pos even (bottom_symm hB hC)
  have a := e (-B) z
  have d := e (1/2-B) z
  have v := h.adm.per (-2*B-(1/2-B)) z
  rw [show -2*B - -B = -B by ring] at a
  rw [show -2*B-(1/2-B)+1 = 1/2-B by ring] at v
  unfold height
  constructor <;> linarith

theorem physical_tooth (hc : Bulk C S) (hd : Data C R F M)
    (m : Material (1/2) 1 (anchor F B c)) (hB : 0 < B) (hC : B < 1/2)
    (h : Cylinder (1/2) 1 1 B (bottom B) (anchor F B c) U) :
    PhysicalCorners.Tooth B F (height U) := by
  refine ⟨h.adm.fixed,fun z _ => h.slopes m (bottom_increment hB hC) z,?_,
    h.compare_scale m one_pos,h.midpoints m ?_ hB hC,
    h.near m one_pos (c := c) (e := F (B,0)-c*B) ?_⟩
  · intro x z t _ _
    simpa only [one_mul,height] using h.adm.lip.z x z t
  · intro p hp
    simp only [anchor,f_even hc hd p hp]
  · intro p
    unfold anchor
    ring

theorem tooth_solution (hc : Bulk C S) (hd : Data C R F M)
    (m : Material (1/2) 1 (anchor F B c)) (hB : 0 < B) (hC : B < 1/2) :
    ∃ U, Cylinder (1/2) 1 1 B (bottom B) (anchor F B c) U ∧
      VariationalGap.Tooth B (height U) := by
  obtain ⟨U,h⟩ := solve_slopes m hB hC (bottom_period hB hC) (bottom_increment hB hC)
  exact ⟨U,h,PhysicalCorners.tooth hd hB hC (physical_tooth hc hd m hB hC h)⟩

end
end IceEntropy.PlaneClass
