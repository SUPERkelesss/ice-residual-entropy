module

public import IceEntropy.DiamondBackground
import all IceEntropy.SquareCost

/-! Identification of the background minimum with the full three-current
problem. The small-force estimate is uniform right up to the two ends of
the vertical interval. Only the horizontal marks have uniform slack there. -/

@[expose] public section
namespace IceEntropy.DiamondBackground
open SquareCost FacetStrict Set DerivedDensities
open PairGraph (diamondCost diamond_bulk)
noncomputable section
variable {b g x y z : ℝ}

theorem w_mem (h : x ∈ Icc (0:ℝ) 1) : 1/2-x ∈ J := by
  constructor <;> linarith [h.1,h.2]

private theorem average (h : Feasible x y z (1/2+b)) (g : ℝ) :
    objective b g (1/2-x) ≤ diamondCost x y z (1/2+b) - g*((y+z-2*x)/3) ∧
    (y ≠ z → x ∈ Ioo (0:ℝ) 1 →
      objective b g (1/2-x) < diamondCost x y z (1/2+b) - g*((y+z-2*x)/3)) := by
  obtain ⟨hx,hy,hz,ht,s⟩ := h
  have v : Feasible y z x (1/2+b) := ⟨hy,hz,hx,ht,by linarith⟩
  have c := (averaging diamond_bulk.convex).pair _ _ _ _ v
  rw [diamond_bulk.convex.cycle _ _ _ _ v] at c
  unfold objective D
  rw [show 1/2-(1/2-x)=x by ring,show 1/2+(1/2-x-b)/2=(y+z)/2 by linarith,
    show 1/2-x-b/3=(y+z-2*x)/3 by linarith]
  exact ⟨sub_le_sub c.1 le_rfl,fun n u => (sub_lt_sub_iff_right _).mpr (c.2 n u)⟩

theorem lower (hb : b ∈ J) (h : Feasible x y z (1/2+b)) (g : ℝ) :
    m b g ≤ diamondCost x y z (1/2+b) - g*((y+z-2*x)/3) :=
  ((selected hb g).2 _ (w_mem h.1)).trans (average h g).1

theorem attained (hb : b ∈ J) (g : ℝ) :
    ∃ x y, Feasible x y y (1/2+b) ∧ (y+y-2*x)/3 = rho b g ∧
      diamondCost x y y (1/2+b) - g*rho b g = m b g := by
  refine ⟨_,_,feasible hb (selected hb g).1,?_,rfl⟩
  unfold rho
  ring

theorem horizontal_margin (hb : b ∈ J) (hs : |rho b g| < 1/20)
    (h : Feasible x y z (1/2+b)) (eq : diamondCost x y z (1/2+b) - g*((y+z-2*x)/3) ≤ m b g) :
    y = z ∧ (y+z-2*x)/3 = rho b g ∧ x ∈ Ioo (1/4:ℝ) (3/4) ∧ y ∈ Ioo (1/4:ℝ) (3/4) := by
  have l := (selected hb g).2 _ (w_mem h.1)
  have u := average h g
  have e := unique hb (w_mem h.1) (u.1.trans eq)
  have s := h.2.2.2.2
  obtain ⟨lo,hi⟩ := abs_lt.mp hs
  unfold rho at lo hi ⊢
  have hx : x ∈ Ioo (1/4:ℝ) (3/4) := by
    constructor <;> linarith only [lo,hi,e,hb.1,hb.2]
  have p : x ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith only [hx.1,hx.2]
  have yz : y = z := by
    by_contra n
    exact (u.2 n p).not_ge (eq.trans l)
  exact ⟨yz,by linarith only [e,s],hx,by
    constructor <;> linarith only [s,yz,lo,hi,e,hb.1,hb.2]⟩

theorem m_zero {R : ℝ → ℝ → ℝ} {F M : ℝ × ℝ → ℝ}
    (d : Data diamondCost R F M) (hb : b ∈ J) : m b 0 = F (b,0) := by
  obtain ⟨x,y,h,_,e⟩ := attained hb 0
  have le := PlanarCost.le_cost diamond_bulk.continuous d.response.optimal d.projection h
  rw [show 1/2+b-1/2=b by ring,sub_self] at le
  obtain ⟨X,Y,Z,v,hj,hm,_⟩ := ResponseLaw.attained diamond_bulk.continuous d.response.optimal
    (show (b,(0:ℝ)) ∈ EndpointAverage.Rectangle from ⟨hb,by norm_num⟩)
  have eq := d.projection X Y Z _ v hm
  rw [show 1/2+b-1/2=b by ring,hj] at eq
  exact le_antisymm (by simpa [eq] using lower hb v 0) (by simpa [← e] using le)

theorem m_le_zero_force (hb : b ∈ J) (g : ℝ) : m b g ≤ m b 0 := by
  have h := (selected hb g).2 _ (selected hb 0).1
  simpa [m,objective,select_zero hb] using h

theorem gain (hb : b ∈ J) (g : ℝ) : m b 0 - m b g ≤ g * rho b g := by
  have l := (selected hb 0).2 _ (selected hb g).1
  unfold m objective at l
  unfold m objective rho
  linarith only [l]

end
end IceEntropy.DiamondBackground
