module

public import IceEntropy.LagToll

/-! Paired signed layers realize the mixed slow density. In physical coordinates their transverse currents have the fixed arithmetic mean. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
noncomputable section

variable {b b' j x y v r ε : ℝ} {s : Bool} {R : ℝ → ℝ → ℝ} {F M : P → ℝ}

open StepProblem (normalized)

def share (s t : Bool) (b x y : ℝ) := (toll s b x+toll t b y)/2

theorem same (s : Bool) (b x : ℝ) : share s s b x x = toll s b x := by
  unfold share
  ring

theorem mid_bound (a : |x| ≤ 1/2) (c : |y| ≤ 1/2) : |(x+y)/2| ≤ 1/2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [a,c,abs_add_le x y]

theorem same_le (h : |b| ≤ 1/2) (a : |x| ≤ 1/2) (c : |y| ≤ 1/2) :
    toll s b ((x+y)/2) ≤ share s s b x y := by
  have z := charge_mix (mem s h a) (mem s h c) (r := 1/2) (by norm_num) (by norm_num)
  rw [← marks_mix,show (1-1/2)*b+1/2*b=b by ring,
    show (1-1/2)*x+1/2*y=(x+y)/2 by ring,mul_zero,mul_zero,add_zero] at z
  unfold share toll cost
  linarith only [z]

theorem orient_energy (b v j : ℝ) :
    MixedSquare.energy (slice diamondCost) (b,j) v = share true false b (v+j) (j-v) := by
  simp only [MixedSquare.energy,share,formula,orient_true,orient_false,neg_sub]

theorem phase_le (d : Data diamondCost R F M)
    (h : |b| ≤ 1/2) (a : |x| ≤ 1/2) (c : |y| ≤ 1/2) :
    M (b,(x+y)/2) ≤ share true false b x y := by
  have e : MixedSquare.Feasible (b,(x+y)/2) ((x-y)/2) := by
    simp only [MixedSquare.Feasible,show (x-y)/2+(x+y)/2=x by ring,
      show (x-y)/2-(x+y)/2= -y by ring,abs_neg]
    exact ⟨a,c⟩
  have t := (d.mixed _ ⟨h,mid_bound a c⟩).2 _ e
  rw [orient_energy,show (x-y)/2+(x+y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at t
  exact t

theorem phase_eq (d : Data diamondCost R F M) (h : |b| ≤ 1/2) (a : |j| ≤ 1/2) :
    ∃ x y, |x| ≤ 1/2 ∧ |y| ≤ 1/2 ∧ (x+y)/2 = j ∧ share true false b x y = M (b,j) := by
  obtain ⟨v,⟨l,r⟩,e⟩ := (d.mixed (b,j) ⟨h,a⟩).1
  rw [orient_energy] at e
  exact ⟨v+j,j-v,l,by rw [abs_sub_comm]; exact r,by ring,e.symm⟩

theorem at_zero (d : Data diamondCost R F M) : M (0,0) = 0 := by
  have z : |(0:ℝ)| ≤ 1/2 := by norm_num
  have u := phase_le d z z z
  obtain ⟨x,y,a,b,_,l⟩ := phase_eq d z z
  simp only [zero_add,zero_div,share,toll,cost_zero] at u
  have t := (bounds true z a).1
  have v := (bounds false z b).1
  unfold share at l
  linarith only [u,l,t,v]

theorem normalized_neg (d : Data diamondCost R F M) (h : |b| ≤ 1/2) (a : |j| ≤ 1/2) :
    normalized M (-b,-j) = M (b,j) := by
  have s := (StepProblem.medium diamond_bulk d).neg (b,j) ⟨h,a⟩
  exact s.trans (by rw [normalized,at_zero d,sub_zero])

end
end IceEntropy.Lag
