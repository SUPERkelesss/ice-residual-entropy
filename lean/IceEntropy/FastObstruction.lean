module

public import IceEntropy.FastLink

/-! No refining sequence tending to an interior slow mean can supply the localized scalar tests at every fixed odd reciprocal depth. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open PlaneClass (energy)
open PlaneClass (Admits cost_flatten slope_shift)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))} {Q : ∀ n, Penalty (ZMod (N n))}
  {R : ℝ → ℝ → ℝ} {F M U W : P → ℝ} {i : ℕ} [NeZero i]
  {B ξ C c ε : ℝ}
  {T : ℕ → P → ℝ} {D : ℕ → ℝ}
  {f : ℝ → ℝ}

theorem Frame.response_le (a : Frame N H β G D B)
    (d : Data diamondCost R F M) (m : Material (1/2) 1 (anchor F B ξ))
    (w : Cylinder (1/2) 1 1 B f (anchor F B ξ) W) (o : Odd i)
    (z : ∀ n, Witness (a.probe W n) (H n) (N n/i) (β n) (G n) (Z n)) :
    DiamondTests.observation R B W (1/(i:ℝ)) ≤ 0 := by
  choose V v p y r using fun n => (valid (z n).field).represent m.x.le m.z.le
  obtain ⟨j,hj,U,u,q,_,lim⟩ := ScalarGrid.compact m.x.le m.z.le v p y a.mean
  exact (a.sub hj).identify_test (Z := fun n => Z (j n)) d m w
    (fun n => z (j n)) (fun n => v (j n)) (fun n => r (j n)) o u q lim

theorem Frame.obstruction (a : Frame N H β G D B)
    (s : Supply N H β G D) : False := by
  obtain ⟨R,F,M,d⟩ := derive diamond_bulk
  obtain ⟨ξ,f,W,m,_,w,h⟩ := PlaneClass.positive_slab diamond_bulk d a.pos a.lt
  have l : Tendsto (fun n : ℕ => 1/((mesh 1 n:ℕ):ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => one_div_pos.mpr (res_pos _)⟩
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop.comp (mesh_limit 1)).inv_tendsto_atTop
  obtain ⟨n,hn⟩ := (l.eventually h).exists
  have o : Odd (mesh 1 n) := by rw [mesh,one_mul]; exact ⟨n,rfl⟩
  obtain ⟨k,hk⟩ := (s _ o).exists_forall_of_atTop
  let j (t : ℕ) := k+t
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun t => Nat.le_add_left t k) tendsto_id
  choose Z z using fun t => hk (j t) (Nat.le_add_right k t) _ (a.tame w.adm.lip (j t))
  exact hn.not_ge ((a.sub hj).response_le (Z := Z) d m w o z)

end
end IceEntropy.Fast
