module

public import IceEntropy.FastObservation

/-! Data for taking the limit of a family of near optimizers. The observation height is the reciprocal of a fixed odd integer. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open PlaneClass (energy)
open scoped BigOperators
noncomputable section

variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))} {Q : ∀ n, Penalty (ZMod (N n))}
  {R : ℝ → ℝ → ℝ} {F M U W : P → ℝ} {i : ℕ} [NeZero i]
  {B ξ C c ε : ℝ}

theorem correction_limit (d : Data diamondCost R F M) (hb : |B| ≤ 1/2)
    (bw : ∀ᶠ n in atTop, |β n| ≤ 1/2) (lb : Tendsto β atTop (𝓝 B))
    (lg : Tendsto G atTop (𝓝 0)) (ξ : ℝ) :
    Tendsto (fun n => correction F B ξ (β n) (G n)) atTop (𝓝 0) := by
  have z : Tendsto (fun n => DiamondBackground.m (β n) (G n)) atTop
      (𝓝 (DiamondBackground.m B 0)) :=
    (DiamondBackground.m_continuous (x := (B,0)) ⟨in_J hb,Set.mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨lb.prodMk_nhds lg,
        bw.mono fun _ w => ⟨in_J w,Set.mem_univ _⟩⟩)
  rw [DiamondBackground.m_zero d (in_J hb)] at z
  have r := (((z.sub ((lg.mul lb).div_const 3)).sub_const (F (B,0))).sub
    ((lb.sub_const B).const_mul ξ)).abs.add lg.abs
  simpa only [correction,floorCost,orient_true,zero_mul,zero_div,sub_zero,sub_self,
    mul_zero,abs_zero,add_zero] using r

def mesh (i n : ℕ) := i*(2*n+1)

instance (i n : ℕ) [NeZero i] : NeZero (mesh i n) :=
  ⟨(Nat.mul_pos (NeZero.pos i) (Nat.succ_pos _)).ne'⟩

theorem mesh_limit (i : ℕ) [NeZero i] : Tendsto (mesh i) atTop atTop :=
  tendsto_atTop_mono (fun n => (show n ≤ 2*n+1 by omega).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos i))) tendsto_id

theorem mesh_coord (i n : ℕ) [NeZero i] :
    coord (mesh i n) (2*n+1) = 1/(i:ℝ) := by
  have h : NeZero (2*n+1) := ⟨by omega⟩
  simpa only [mesh,one_mul,ScalarGrid.coord,Nat.cast_one] using scale_coord i (2*n+1) 1

def Divisible (N : ℕ → ℕ) := ∀ i : ℕ, Odd i → ∀ᶠ n in atTop, i ∣ N n

omit [∀ n, NeZero (N n)] in
theorem Divisible.sub {j : ℕ → ℕ} (a : Divisible N) (h : Tendsto j atTop atTop) :
    Divisible (N ∘ j) := fun _ o => h.eventually (a _ o)

structure LimitData (i : ℕ) (N H : ℕ → ℕ) [∀ n, NeZero (N n)]
    (β : ℕ → ℝ) (Z : ∀ n, Flow (ZMod (N n))) (V : ℕ → P → ℝ)
    (F : P → ℝ) (B ξ C : ℝ) : Prop where
  many : Tendsto H atTop atTop
  div : Divisible N
  odd : Odd i
  valid : ∀ n, Scalar up (H n*N n) (β n) (Z n)
  lip : ∀ n, Lip (1/2) 1 (V n)
  pres : ∀ n, Presents (N n) (H n*N n) (V n) (Z n)
  test : Upper (fun n => response (Z n) (N n/i) (β n)) 0
  bound : ∀ h : ℕ, Upper (fun n => account F B ξ (Z n) (h*N n)) C

omit [NeZero i] in
theorem LimitData.fixed (a : LimitData i N H β Z V F B ξ C) (h : ℕ) :
    ∀ᶠ n in atTop, Scalar up (h*N n) (β n) (Z n) ∧ Presents (N n) (h*N n) (V n) (Z n) := by
  filter_upwards [a.many.eventually (eventually_ge_atTop h)] with n hn
  have e := Nat.mul_le_mul_right (N n) hn
  exact ⟨cut (a.valid n) e,fun k hk => (a.pres n).1 k (hk.trans e),
    fun k hk => (a.pres n).2 k (hk.trans_le e)⟩

end
end IceEntropy.Fast
