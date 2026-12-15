module

public import IceEntropy.SlowTie

/-! Projected bottom primitives agree with the physical currents at every block boundary. At half a period the primitive is the step reward. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
noncomputable section

variable {L N l T d : ℕ} [NeZero L] [NeZero N] {σ τ : ℕ → Bool}
  {c g ζ δ η ε C : ℝ} {U V : Flow (Space L N)}
  {i h : ℕ} {R : ℝ → ℝ → ℝ} {F M W Z : LogGeometry.P → ℝ} {A : Flow (ZMod (L*N))}

theorem band_lt (y : ZMod (L*N)) (i : ℕ) :
    (band N y).val < i ↔ y.val < i*N := by
  have h := (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr y.val_lt
  rw [band,ZMod.val_natCast_of_lt h,Nat.div_lt_iff_lt_mul (NeZero.pos N)]

theorem primitive_profile (U : Flow (Space L N)) (i : ℕ) :
    Fast.primitive (profile (U.b 0)) i = Fast.primitive ((collapse U).b 0) (i*N) := by
  rw [Fast.primitive,← via_profile,Fast.primitive,dot,avg_rect]
  simp only [Fast.test,ramp,part,band_lt,← mul_expect,collapse,meanX,dot,zero_mul]

theorem primitive_close {f g : ZMod L → ℝ} (i : ℕ) :
    |Fast.primitive f i-Fast.primitive g i| ≤ gap f g := by
  rw [Fast.primitive,Fast.primitive,dot,dot,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun p _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by simpa [Fast.test] using ramp_bound i 1 0 p)

theorem half_edge (L N : ℕ) [NeZero L] [NeZero N] (h : Even L) :
    edge L N ≤ L*N ∧ coord (L*N) (edge L N) = 1/2 := by
  refine ⟨Nat.mul_le_mul_right N (Nat.div_le_self _ _),?_⟩
  rw [edge,ScalarGrid.scale_coord,ScalarGrid.coord,div_eq_div_iff (res_pos L).ne'
    (by norm_num : (2:ℝ) ≠ 0),one_mul]
  exact_mod_cast Nat.div_mul_cancel h.two_dvd

theorem primitive_reward (h : Even L)
    (e : ∀ i ≤ L*N, |Fast.primitive (A.b 0) i-(W 0-W (coord (L*N) i,0))| ≤ δ) (c : ℝ) :
    |c*Fast.primitive (A.b 0) (edge L N)-Reward c W| ≤ |c| * δ := by
  obtain ⟨l,u⟩ := half_edge L N h
  have y := e _ l
  rw [u] at y
  rw [Reward,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left y (abs_nonneg _)

end
end IceEntropy.Slow
