module

public import IceEntropy.LagTransport

/-! An arbitrary fixed slab, block length and accuracy are allowed. The smoothing width is fixed before sending the horizontal resolution to infinity. -/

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
  {h : ℕ} {δ : ℝ}

def CanSwitch (N T s : ℕ) [NeZero N] (δ : ℝ) :=
  ∀ {A : Split N}, Good T A → ∀ (σ τ : ℕ → Bool), Cycles s τ →
    ∃ W : Split N, Good T W ∧
      (∀ i, |Fast.primitive (W.b 0) i-Fast.primitive (A.b 0) i| ≤ δ) ∧
      payment W σ (other τ) T/N ≤ payment A σ τ T/N + δ

theorem switch_of (l : 0 < m) (d : 0 ≤ r) (e : r ≤ 1) (b : Cheap r ε)
    (p : 0 ≤ ε) (f : s*(1/(m:ℝ)) ≤ r)
    (w : r/2+2*m/(N:ℝ) ≤ δ) (y : h*ε+s*bulkP 0/(N:ℝ) ≤ δ) :
    CanSwitch N (h*N) s δ := by
  intro A g σ τ c
  have z := smooth_ready g l d e
  refine ⟨_,z.good f,fun i => ?_,?_⟩
  · rw [delay_bottom]
    exact (primitive_wash (g.bound _ (Nat.zero_le _)) l d i).trans w
  have j := z.transport f b c p σ
  have k := smooth_cost g l d e σ τ
  rw [div_le_iff₀ (res_pos N),add_mul,div_mul_cancel₀ _ (res_pos N).ne']
  have v := mul_le_mul_of_nonneg_right y (res_pos N).le
  rw [add_mul,div_mul_cancel₀ _ (res_pos N).ne'] at v
  push_cast at j
  linarith only [j,k,v]

theorem const_div (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem switching (h s : ℕ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], CanSwitch N (h*N) s δ := by
  let ε := δ/((h:ℝ)+1)
  have p : 0 < ε := by unfold ε; positivity
  have a : ε ≤ δ := by
    unfold ε
    exact div_le_self hd.le (by simp)
  have l : h*ε < δ := by
    have e : ((h:ℝ)+1)*ε = δ := mul_div_cancel₀ _ (by positivity)
    linarith only [p,e]
  obtain ⟨r,d,e,b,j⟩ := uniform p
  have z := const_div s
  have z' : Tendsto (fun m : ℕ => s*(1/(m:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_one_div] using z
  obtain ⟨m,u,o⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (z'.eventually (gt_mem_nhds d))).exists
  have t : r/2 < δ := by linarith only [d,b,a]
  have x := (const_div (2*m)).const_add (r/2)
  have y := (const_div (s*bulkP 0)).const_add (h*ε)
  rw [add_zero] at x y
  filter_upwards [x.eventually (gt_mem_nhds t),y.eventually (gt_mem_nhds l)] with N g k
  intro inst
  exact switch_of u d.le e j p.le o.le g.le k.le

end
end IceEntropy.Lag
