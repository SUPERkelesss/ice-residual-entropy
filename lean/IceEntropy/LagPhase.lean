module

public import IceEntropy.LagMixture

/-! Both choices of the first phase have the same effective density. Changing the level by one full layer block switches phase. -/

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

theorem opposite_le (d : Data diamondCost R F M) (s : Bool)
    (h : |b| ≤ 1/2) (a : |x| ≤ 1/2) (c : |y| ≤ 1/2) :
    normalized M (-b,-((x+y)/2)) ≤ share s (!s) b x y := by
  rw [normalized_neg d h (mid_bound a c)]
  cases s
  · rw [add_comm x y,show share false (!false) b x y = share true false b y x from
      congrArg (· / 2) (add_comm _ _)]
    exact phase_le d h c a
  exact phase_le d h a c

theorem opposite_eq (d : Data diamondCost R F M) (s : Bool)
    (h : |b| ≤ 1/2) (a : |j| ≤ 1/2) :
    ∃ x y, |x| ≤ 1/2 ∧ |y| ≤ 1/2 ∧ (x+y)/2 = -j ∧
      share s (!s) (-b) x y = normalized M (b,j) := by
  obtain ⟨x,y,u,v,e,g⟩ := phase_eq d (b := -b) (j := -j)
    (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [← normalized_neg d (b := -b) (j := -j) (by rwa [abs_neg]) (by rwa [abs_neg]),
    neg_neg,neg_neg] at g
  cases s
  · exact ⟨y,x,v,u,by rw [add_comm,e],(congrArg (· / 2) (add_comm _ _)).trans g⟩
  exact ⟨x,y,u,v,e,g⟩

def phases (k : ℕ) := decide (k % 2 = 0)

theorem toggle (d k : ℕ) : stretch d phases (k+width d) = !stretch d phases k := by
  have h : 0 < width d := Nat.succ_pos _
  rw [stretch,stretch,Nat.add_div_right _ h]
  unfold phases
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem toll_mean {ι : Type} {I : Finset ι} (ne : I.Nonempty) (s : Bool)
    {f g : ι → ℝ} (h : ∀ i ∈ I, |f i| ≤ 1/2) (k : ∀ i ∈ I, |g i| ≤ 1/2) :
    toll s (𝔼 i ∈ I, f i) (𝔼 i ∈ I, g i) ≤ 𝔼 i ∈ I, toll s (f i) (g i) := by
  have e := jensen ne (fun i hi => mem s (h i hi) (k i hi))
  rw [← marks_avg ne s f (fun _ => 0) g,expect_const ne] at e
  exact e

end
end IceEntropy.Lag
