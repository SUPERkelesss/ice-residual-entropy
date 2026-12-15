module

public import IceEntropy.FastBundle

/-! Charge the transverse discrepancy only on the measured subslab, retaining the energy lower bound on all remaining layers. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {R : ℝ → ℝ → ℝ} {F M U : P → ℝ} {ξ b j y : ℝ}
  {l K i : ℕ} [NeZero K] [NeZero l] {c : ℝ} {A : ℕ → ℕ → Tilt}

theorem control_zero (d : Data diamondCost R F M) : Controls R F 0 0 := by
  intro a ha
  rw [zero_mul,add_zero]
  exact charge_least d ha

omit [NeZero K] in
theorem cell_control (h : Controls R F ε c) (v : Scalar up (t*l) b V)
    (p : Presents N (t*l) U V) (e : N = K*l) (a : i < K) (z : k < t) (B ξ : ℝ) :
    anchor F B ξ (avg K l U i k) + c*(ScalarGrid.observed R (avg K l U i k)
      - ScalarGrid.coarse l (fun x y => direction (field V x y)) i k - ε) ≤
    ScalarGrid.coarse l (fun x y => anchored F B ξ (field V x y)) i k := by
  obtain ⟨w,o⟩ := bundle_cost (A := field V) (i := i) (k := k) (l := l)
    (fun _ _ _ hy => v.free.ok _ (shifted_lt z hy) _) F B ξ
  have l' := h _ w
  unfold anchored at o
  rw [slope_bundle p e a z,direction_bundle] at l'
  rw [slope_bundle p e a z] at o
  unfold anchor anchored
  linarith only [l',o]

theorem observation_bound (d : Data diamondCost R F M) (h : Controls R F ε c)
    (v : Scalar up (t*l) b V) (p : Presents N (t*l) U V)
    (e : N = K*l) (z : m ≤ t) (B ξ : ℝ) :
    action K t (anchor F B ξ) (avg K l U) +
      c*(action K m (ScalarGrid.observed R) (avg K l U)-response V (m*l) b-coord K m*ε)
    ≤ account F B ξ V (t*l) := by
  subst N
  have r := total_mono (K := K) (t := m) (fun _ hi _ hk =>
    cell_control h v p rfl hi (hk.trans_le z) B ξ)
  rw [total_add,total_mul,total_sub,total_sub,total_const,grouped K m l (fun x y =>
    direction (field V x y)),partial_response v (Nat.mul_le_mul_right l z)] at r
  have g (i) (hi : i < K) (k) (hk : k < t) :=
    cell_control (control_zero d) v p rfl hi hk B ξ
  simp only [zero_mul,add_zero] at g
  have l' := total_cut z g
  rw [grouped K t l] at l'
  unfold ScalarGrid.action account
  linarith only [r,l']

end
end IceEntropy.Fast
