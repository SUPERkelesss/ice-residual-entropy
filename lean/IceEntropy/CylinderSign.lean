module

public import IceEntropy.CylinderTooth
import all IceEntropy.CornerDrop

/-! PC Theorem 3 for an actual uniquely minimizing periodic extension. -/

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

theorem Cylinder.barrier (m : Material (1/2) 1 L)
    (h : Cylinder (1/2) 1 1 B f L U) (ht : 0 < τ) (hs : 8*τ ≤ 1) :
    RectangleComparison (height U) τ := by
  let q : P := (1/4,11/12)
  let A := affine q (-τ/16)
  have e (x z) : CornerDrop.plane τ x z = A (x,z) := by
    simp only [CornerDrop.plane,A,affine,q]
    ring
  have hr : -4*τ < 4*τ := by linarith
  have hq : q ∈ rect (1/2) 1 := by norm_num [rect,q]
  have d := h.box m one_pos (show 4*τ ≤ -4*τ+1 by linarith) (t := τ)
  have c := affine_dirichlet m hq (-τ/16) hr ht
  have abs (x) : |x| ≤ 4*τ ↔ x ∈ Icc (-4*τ) (4*τ) := by rw [abs_le,neg_mul]; rfl
  intro bot top left right x hx z hz
  simp only [e,height,abs] at bot top left right hx ⊢
  exact d.box_compare m hr ht c bot top left right x hx z hz

theorem modified_solution (m : Material (1/2) 1 (anchor F B c))
    (hB : 0 < B) (hC : B < 1/2) (h : Cylinder (1/2) 1 1 B (bottom B) (anchor F B c) U)
    (ht : 0 < τ) (hs : 4*τ < min B (1/2-B)) :
    ∃ f V, Slopes f ∧ Cylinder (1/2) 1 1 B f (anchor F B c) V ∧
      Modified (height U) (height V) τ ∧ PlanarResponse.trace B τ (height V) := by
  obtain ⟨f,hf,le,s,k⟩ := exists_insert hB hC ht hs
  obtain ⟨V,v⟩ := solve_slopes m hB hC hf s
  have eq : PlanarResponse.trace B τ (height V) :=
    fun x hx => (v.adm.fixed x).trans (k x hx)
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp hs
  refine ⟨f,V,s,v,⟨fun x _ z _ => v.compare m one_pos h le (x,z),?_,
    v.barrier m ht (by linarith)⟩,eq⟩
  intro x hx
  have i : x ∈ Icc (-2*B) (1-2*B) := by
    rw [abs_le] at hx
    constructor <;> linarith
  rw [eq x i,show height U x 0 = bottom B x from h.adm.fixed x,bottom_formula hB hC i]

/-- A fixed bottom excitation. Its sign holds at every sufficiently small
positive depth and the height is unique for the prescribed trace. -/
theorem positive_slab (hc : Bulk C S) (hd : Data C R F M)
    (hB : 0 < B) (hC : B < 1/2) :
    ∃ c f U, Material (1/2) 1 (anchor F B c) ∧ Slopes f ∧
      Cylinder (1/2) 1 1 B f (anchor F B c) U ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < PlanarResponse.integral B R
        (VariationalGap.slope (height U)) (VariationalGap.flux (height U)) t := by
  obtain ⟨c,m⟩ := supported_F hc hd hB hC
  obtain ⟨H,h,a⟩ := tooth_solution hc hd m hB hC
  obtain ⟨τ,hτ,hs,sign⟩ := PlanarResponse.sign hd.response hB hC a.bottom_eq a.horizontal
    a.comparison a.down a.mid a.angular
  obtain ⟨f,U,s,u,hu,eq⟩ := modified_solution m hB hC h hτ hs
  have horiz : ∀ x y z, x ≤ y →
      0 ≤ height U y z - height U x z ∧ height U y z - height U x z ≤ (y-x)/2 :=
    fun x y z => u.slopes m s z x y
  have vert : ∀ x z t, |height U x z - height U x t| ≤ |z-t| := by
    intro x z t
    simpa only [one_mul,height] using u.adm.lip.z x z t
  have ev := sign _ _ _ hu eq (LipschitzHeight.primitive _ horiz vert) 0 (by positivity)
  refine ⟨c,f,U,m,s,u,?_⟩
  filter_upwards [ev,self_mem_nhdsWithin] with t he ht
  have i := (lt_div_iff₀ (show 0 < t from ht)).mp he
  rw [zero_mul] at i
  exact i

end
end IceEntropy.PlaneClass
