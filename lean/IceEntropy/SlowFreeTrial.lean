module

public import IceEntropy.SlowPrimitive

/-! The washed data pass the bounded-difference test before the mesh is chosen. A sampled trial may therefore keep a free top even when the reference problem is sealed. -/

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

theorem data_test (L N : ℕ) [NeZero L] [NeZero N] (hl : 0 < l) (c g : ℝ) :
    Test L N (size L c g) (field N (data L N l c g)) := by
  have b : 0 ≤ L*(|c|+|g|) := by positivity
  have q : 2*(L*(|c|+|g|)) ≤ size L c g := by unfold size; linarith only [b]
  constructor
  · intro p
    rw [field,abs_mul,abs_of_pos (res_pos _)]
    exact mul_le_mul_of_nonneg_left ((signal_bound hl c g p.2).trans (by linarith only [b,q]))
      (res_pos N).le
  intro p v hv
  rw [field,field,← mul_sub,abs_mul,abs_of_pos (res_pos _)]
  rcases hv with rfl|rfl
  · simpa only [data,vertical,X,east,Prod.snd_add,add_zero,sub_self,abs_zero,mul_zero]
      using size_nonneg L c g
  have w := running_step (Nat.mul_pos hl (NeZero.pos N)) (1:ZMod (L*N))
    (ramp_bound (edge L N) (L*c) (g/N)) p.2
  rw [amp] at w
  refine (mul_le_mul_of_nonneg_left w (res_pos N).le).trans (le_trans ?_ q)
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hl (NeZero.pos N)) :
    (0:ℝ) < ↑(l*N)),mul_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hl)) (by positivity)

omit [NeZero L] [NeZero N] in
theorem free_extend (a : Free 0 1 1 σ T A) :
    Free (X L N) (Y L N) 1 σ T (extendX N A) := by
  refine ⟨?_,fun k hk p => a.ok k hk p.2,fun p => a.base p.2⟩
  intro k hk p
  simpa [extendX,vertical,X,Y,east,north,diff] using a.div k hk p.2

theorem free_trial (hl : 0 < l) (s : CanSeal L h N (size L c g) η)
    (v : Free 0 1 1 (stretch d σ) (h*N) A) {hz : 0 ≤ ζ}
    (u : reference L N l (h*N) d σ c g ζ hz U) :
    net N A (stretch d σ) (h*N) (signal L N l c g) ≤
      net N (collapse U) (stretch d σ) (h*N) (signal L N l c g) + ζ + η := by
  obtain ⟨V,w,e⟩ := s (data_test L N hl c g) (free_extend v)
  have b := div_le_div_of_nonneg_right e (res_pos N).le
  rw [add_div,mul_div_cancel_left₀ _ (res_pos N).ne',← net_eq,← net_eq,data,
    extendX_net] at b
  exact b.trans (add_le_add_left (((w.le_optimum N _).trans u.bound).trans
    (add_le_add_left (collapse_net u.1.ok _) _)) _)

end
end IceEntropy.Slow
