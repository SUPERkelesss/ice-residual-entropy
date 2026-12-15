module

public import IceEntropy.LagReady
public import IceEntropy.LagRepresent

/-! Horizontal averaging followed by a contraction gives both the margin and the layer-to-layer control. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
noncomputable section

variable {N T k m s i : ℕ} [NeZero N] {σ τ : ℕ → Bool}
  {A : Split N} {V : Flow (ZMod N)} {r ε c : ℝ} {R : ℝ → ℝ → ℝ} {F M U : P → ℝ}
  {f : ZMod N → ℝ}

def wash (m : ℕ) (r : ℝ) (f : ZMod N → ℝ) (p : ZMod N) := (1-r)*running m 1 f p

def smooth (m : ℕ) (r : ℝ) (A : Split N) : Split N where
  b k := wash m r (A.b k)
  a k := wash m r (A.a k)
  v k := wash m r (A.v k)

omit [NeZero N] in
theorem wash_bound (l : 0 < m) (e : r ≤ 1) (h : ∀ x, |f x| ≤ 1/2) (p) :
    |wash m r f p| ≤ (1-r)/2 := by
  rw [wash,abs_mul,abs_of_nonneg (sub_nonneg.mpr e)]
  exact (mul_le_mul_of_nonneg_left (running_bound l 1 h p) (sub_nonneg.mpr e)).trans_eq (by ring)

omit [NeZero N] in
theorem wash_step (l : 0 < m) (d : 0 ≤ r) (e : r ≤ 1) (h : ∀ x, |f x| ≤ 1/2) (p) :
    |diff 1 (wash m r f) p| ≤ 1/(m:ℝ) := by
  rw [diff,wash,wash,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr e)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ d)).trans ?_
  simpa only [sub_add_cancel,show (2:ℝ)*(1/2)=1 by norm_num] using running_step l 1 h (p-1)

theorem smooth_div (g : Good T A) (m : ℕ) (r : ℝ) (h : k < T) (p : ZMod N) :
    (smooth m r A).b k p = (smooth m r A).b (k+1) p + diff 1 (mid (smooth m r A) k) p := by
  have z (i : ℕ) : p + i • (1:ZMod N) - 1 = p-1 + i • (1:ZMod N) := by abel
  simp only [smooth,wash,running,g.div k h,diff,mid,z,expect_add_distrib,expect_sub_distrib,
    ← expect_div]
  ring

theorem wash_mean (l : 0 < m) (f : ZMod N → ℝ) (r : ℝ) :
    (𝔼 x, wash m r f x) = (1-r)*(𝔼 x, f x) := by
  simp only [wash,running,← mul_expect]
  rw [expect_comm]
  simp only [slide_mean,expect_const (nonempty_range_iff.mpr l.ne')]

theorem smooth_ready (g : Good T A) (l : 0 < m) (d : 0 ≤ r) (e : r ≤ 1) :
    Ready T r (1/(m:ℝ)) (smooth m r A) := by
  have a : (1-r)/2 ≤ 1/2 := by linarith
  refine ⟨⟨?_,fun _ hk p => (wash_bound l e (g.bound _ hk) p).trans a,
    fun _ hk p => (wash_bound l e (g.left _ hk) p).trans a,
    fun _ hk p => (wash_bound l e (g.right _ hk) p).trans a,
    fun _ => smooth_div g m r⟩,d,by positivity,fun _ hk => wash_bound l e (g.bound _ hk),
    fun _ hk => wash_step l d e (g.right _ hk),?_⟩
  · simp only [smooth,wash_mean l,g.mass,mul_zero]
  intro k hk p
  have y := abs_le.mp (wash_step l d e (g.left _ hk) p)
  have z := abs_le.mp (wash_step l d e (g.right _ hk) p)
  rw [smooth_div g m r hk,abs_le]
  simp only [diff,smooth,mid] at y z ⊢
  constructor <;> linarith only [y,z]

end
end IceEntropy.Lag
