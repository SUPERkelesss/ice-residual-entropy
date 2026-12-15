module

public import IceEntropy.LagWash

/-! Smoothing costs no bulk energy. Every cumulative bottom flux changes by at most the contraction error plus a boundary term. -/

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

theorem wash_toll (s : Bool) {f g : ZMod N → ℝ}
    (b : ∀ p, |f p| ≤ 1/2) (q : ∀ p, |g p| ≤ 1/2)
    (l : 0 < m) (d : 0 ≤ r) (e : r ≤ 1) :
    (𝔼 x, toll s (wash m r f x) (wash m r g x)) ≤ 𝔼 x, toll s (f x) (g x) := by
  have ne := nonempty_range_iff.mpr l.ne'
  have h (x : ZMod N) := (compress (s := s) (running_bound l 1 b x)
    (running_bound l 1 q x) d e).trans (toll_mean ne s (fun i _ => b (x+i • 1))
      (fun i _ => q (x+i • 1)))
  refine (expect_le_expect (s := univ) (fun x _ => h x)).trans_eq ?_
  rw [expect_comm]
  exact (expect_congr rfl (g := fun _ => 𝔼 x, toll s (f x) (g x))
    fun i _ => slide_mean (i • 1) (fun x => toll s (f x) (g x))).trans (expect_const ne _)

theorem smooth_cost (g : Good T A) (l : 0 < m) (d : 0 ≤ r) (e : r ≤ 1) (σ τ : ℕ → Bool) :
    payment (smooth m r A) σ τ T ≤ payment A σ τ T := by
  unfold payment subtotal
  exact div_le_div_of_nonneg_right (add_le_add
    (sum_le_sum fun k hk => wash_toll (σ k) (g.bound _ (mem_range.mp hk))
      (g.left _ (mem_range.mp hk)) l d e)
    (sum_le_sum fun k hk => wash_toll (τ k) (g.bound _ (mem_range.mp hk))
      (g.right _ (mem_range.mp hk)) l d e)) (by norm_num)

theorem primitive_slide {f : ZMod N → ℝ} (b : ∀ x, |f x| ≤ 1/2) (i j : ℕ) :
    |Fast.primitive (slide (j • 1) f) i-Fast.primitive f i| ≤ 2*j/(N:ℝ) := by
  let t := Fast.test N i
  let z := j • (1:ZMod N)
  rw [Fast.primitive,Fast.primitive,dot_slide]
  have h : gap (slide (-z) t) t ≤ j * gap (slide 1 t) t := by
    rw [← slide_gap z,gap_comm]
    have e : slide z (slide (-z) t) = t := by funext x; simp [slide]
    rw [e]
    exact slide_steps _ _ _
  have q := (Fast.test_budget N i).var 1 (.inl rfl)
  have u := Localize.dot_gap (slide (-z) t) t f b
  rw [dot_sub,show dot f (slide (-z) t) = dot (slide (-z) t) f by simp [dot,mul_comm],
    show dot f t = dot t f by simp [dot,mul_comm]] at u
  refine u.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_)
  rw [le_div_iff₀ (res_pos N)]
  change (N:ℝ)*gap (slide 1 t) t ≤ 4 at q
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) j)]

theorem primitive_wash {f : ZMod N → ℝ} (b : ∀ x, |f x| ≤ 1/2)
    (l : 0 < m) (d : 0 ≤ r) (i : ℕ) :
    |Fast.primitive (wash m r f) i-Fast.primitive f i| ≤ r/2 + 2*m/(N:ℝ) := by
  have y : Fast.primitive (running m 1 f) i =
      𝔼 j ∈ range m, Fast.primitive (slide (j • 1) f) i := by
    simp only [Fast.primitive,dot,running,mul_expect,slide]
    rw [expect_comm]
  have o : Fast.primitive (wash m r f) i = (1-r)*Fast.primitive (running m 1 f) i := by
    simp only [Fast.primitive,dot,wash,mul_expect]
    exact expect_congr rfl fun _ _ => by ring
  rw [o]
  apply (abs_sub_le _ (Fast.primitive (running m 1 f) i) _).trans
  apply add_le_add
  · rw [show ∀ x : ℝ, (1-r)*x-x= -(r*x) from fun _ => by ring,abs_neg,abs_mul,abs_of_nonneg d]
    exact (mul_le_mul_of_nonneg_left (Fast.primitive_bound (running_bound l 1 b) _) d).trans_eq
      (by ring)
  rw [y]
  apply abs_mean_const (nonempty_range_iff.mpr l.ne')
  intro j hj
  exact (primitive_slide b i j).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le) (by norm_num)) (res_pos N).le)

end
end IceEntropy.Lag
