module

public import IceEntropy.SlowVary
public import IceEntropy.FastTraceLimit

/-! Convergence of translated finite averages via primitive identities at the two endpoints. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
open PlaneClass (Lip Material Period FiniteCost cell energy)
open StepProblem (Optimal)
open ScalarGrid (ix ix_meas ix_mean pointwise)
open MeasureTheory
noncomputable section

variable {D L h j : ℕ → ℕ} [∀ n, NeZero (D n)] [∀ n, NeZero (L n)]
  {b : ∀ n, ZMod (L n) → ℝ} {δ : ℕ → ℝ} {Z : ℕ → P → ℝ}
  {R : ℝ → ℝ → ℝ} {F M U V W : P → ℝ} {a c ε : ℝ}

structure Profiles (L : ℕ → ℕ) [∀ n, NeZero (L n)] (b : ∀ n, ZMod (L n) → ℝ)
    (Z : ℕ → P → ℝ) (δ : ℕ → ℝ) (U : P → ℝ) : Prop where
  fine : Tendsto L atTop atTop
  full : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop, k ∣ L n
  lip : ∀ n, BoundedSlope (Z n)
  conv : TendstoLocallyUniformly Z U atTop
  small : Tendsto δ atTop (𝓝 0)
  close : ∀ n, Follows (b n) (Z n) (δ n)
  regular : ∀ n, Vary (b n) (δ n)

variable {k : ℕ} {x : ℝ}

theorem placed {d i : ℕ} [NeZero d] (e : k ∣ d) (hk : 2 ≤ k)
    (p : x ∈ Set.Icc (0:ℝ) (1/4)) (h : i = ix d x) :
    i + d/k ≤ d ∧ coord d (i+d/k) = coord d i + 1/(k:ℝ) := by
  have hk' : 0 < k := by omega
  have y : coord d (i+d/k) = coord d i + 1/(k:ℝ) := by
    rw [ScalarGrid.coord,Nat.cast_add,add_div,ratio e hk']; rfl
  refine ⟨?_,y⟩
  have r : 1/(k:ℝ) ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have a : coord d i ≤ 1/4 := h ▸ ((ScalarGrid.ix_cell d p.1).1.trans p.2)
  have z : coord d (i+d/k) ≤ 1 := by rw [y]; linarith only [a,r]
  rw [ScalarGrid.coord,div_le_iff₀ (res_pos d),one_mul] at z
  exact_mod_cast z

namespace Profiles
variable (s : Profiles L b Z δ U)
include s

theorem primitive {i : ℕ → ℕ} (h : ∀ᶠ n in atTop, i n ≤ L n)
    (g : Tendsto (fun n => coord (L n) (i n)) atTop (𝓝 x)) :
    Tendsto (fun n => Fast.primitive (b n) (i n)) atTop (𝓝 (U 0-U (x,0))) := by
  let u := fun n => coord (L n) (i n)
  have z := ((s.small.const_mul 3).add (((g.sub_const x).abs).const_mul (1/2:ℝ))).add
    (((pointwise s.conv 0).sub (pointwise s.conv (x,0))).sub_const (U 0-U (x,0))).abs
  simp only [sub_self,abs_zero,mul_zero,add_zero] at z
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h,z.eventually (gt_mem_nhds he)] with n hn zn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ zn
  refine (abs_sub_le _ (Z n 0-Z n (x,0)) _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub_le _ (Z n 0-Z n (u n,0)) _).trans (add_le_add (s.close n _ hn) ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (s.lip n).x _ _ _

theorem value (hk : 2 ≤ k) (p : x ∈ Set.Icc (0:ℝ) (1/4)) :
    Tendsto (fun n => running (L n/k) 1 (b n) (ix (L n) x)) atTop (𝓝 (secant U k x)) := by
  let i := fun n => ix (L n) x
  have kpos : 0 < k := by omega
  have r := s.full k kpos
  have y := Fast.coord_limit s.fine p.1
  have t : Tendsto (fun n => coord (L n) (i n + L n/k)) atTop (𝓝 (x+1/(k:ℝ))) := by
    apply (y.add_const _).congr'
    filter_upwards [r] with n hn
    exact (placed hn hk p rfl).2.symm
  have v := s.primitive (i := i) (.of_forall fun n =>
    (ScalarGrid.ix_lt (show x ∈ Set.Ico 0 (coord (L n) (L n)) by
      rw [ScalarGrid.coord_one]; exact ⟨p.1,p.2.trans_lt (by norm_num)⟩)).le) y
  have u := s.primitive (r.mono fun _ e => (placed e hk p rfl).1) t
  have f := (u.sub v).const_mul (k:ℝ)
  rw [sub_sub_sub_cancel_left] at f
  apply f.congr'
  filter_upwards [r] with n hn
  exact (running_sum (b n) hn kpos (placed hn hk p rfl).1).symm

end Profiles

end
end IceEntropy.Slow
