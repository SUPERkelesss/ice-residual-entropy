module

public import IceEntropy.FastAligned

/-! Pass both bounds for the same finite optimizer to the half-cylinder. No nonlinear weak continuity of the response is used. -/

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

namespace LimitData
variable (a : LimitData i N H β Z V F B ξ C)
  (d : Data diamondCost R F M) (m : Material (1/2) 1 (anchor F B ξ))
  (u : Lip (1/2) 1 U) (w : TendstoLocallyUniformly V U atTop)

include a
omit [NeZero i] in
theorem meshes (n : ℕ) : ∀ᶠ j in atTop, mesh i n ∣ N j :=
  a.div _ (a.odd.mul (show Odd (2*n+1) from ⟨n,rfl⟩))

include d m u w

theorem lower : FiniteCost (anchor F B ξ) (cell 1) U ∧
    energy (anchor F B ξ) (cell 1) U ≤ C := by
  apply ScalarGrid.lower m u a.lip w (mesh_limit i) a.meshes
  intro h
  apply (a.bound h).mono
  filter_upwards [a.fixed h] with n l
  exact price_le d l.1 l.2 _ _

theorem estimate (r : Controls R F ε c) (pos : 0 < c) :
    energy (anchor F B ξ) (cell 1) U +
      c*(energy (ScalarGrid.observed R) (box (1/(i:ℝ))) U - 1/(i:ℝ)*ε) ≤ C := by
  obtain ⟨j,hj,l,z,e,p⟩ := ScalarGrid.select w a.meshes
  have obs := avg_limit (l := l) m.x.le m.z.le (observed_cont d.response) u
    (fun n => a.lip (j n)) (mesh_limit i) (.of_forall fun n => mesh_coord i n) (p _)
  rw [← le_sub_iff_add_le]
  refine (exhaust m u ?_).2
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have lim := avg_limit (l := l) m.x.le m.z.le m.cont u
    (fun n => a.lip (j n)) (mesh_limit i)
    (.of_forall fun n => coord_multiple (mesh i n) h) (p h)
  have q := ((a.bound h).add (upper_scale a.test pos)).comp hj
  rw [add_zero] at q
  rw [le_sub_iff_add_le]
  apply q.le (lim.add ((obs.sub_const _).const_mul _))
  filter_upwards [hj.eventually (a.fixed h)] with n g
  exact aligned n d r hh g.1 g.2 (e n) _ _

theorem nonpositive (e : C ≤ energy (anchor F B ξ) (cell 1) U) :
    energy (ScalarGrid.observed R) (box (1/(i:ℝ))) U ≤ 0 := by
  by_contra! h
  have p := res_pos i
  let ε := energy (ScalarGrid.observed R) (box (1/(i:ℝ))) U*i/2
  have t : 0 < ε := by unfold ε; positivity
  obtain ⟨c,hc,l⟩ := separation d t
  have b := (a.estimate d m u w l hc).trans e
  have q : 1/(i:ℝ)*ε = energy (ScalarGrid.observed R) (box (1/(i:ℝ))) U/2 := by
    unfold ε
    field_simp
  rw [q] at b
  exact (lt_add_of_pos_right _ (mul_pos hc (sub_pos.mpr (half_lt_self h)))).not_ge b

end LimitData

end
end IceEntropy.Fast
