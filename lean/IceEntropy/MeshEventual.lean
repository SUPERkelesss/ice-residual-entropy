module

public import IceEntropy.MeshSquare

/-! Finite-height comparison with arbitrarily small error in the
macroscopic normalization. Tile size is chosen first, then horizontal
and vertical resolution. The bounds are simultaneous in the tests. -/

@[expose] public section
namespace IceEntropy.Mesh
open Filter Topology Prism ThermodynamicLimit OpenRouting
open PairGraph (bulkP)
noncomputable section

theorem small_factor (D : ℝ) {η : ℝ} (h : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r*D ≤ η := by
  let r := min 1 (η/(|D|+1))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,min_le_left _ _,?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self D).trans (by linarith)) hr.le).trans
    ((le_div_iff₀ (by positivity : 0 < |D|+1)).mp (min_le_right _ _))

variable {L H d N : ℕ} {C η : ℝ}

theorem Bound.mono [NeZero L] [NeZero N] {σ τ : ℕ → Bool} {g : Space L N → ℝ} {u v : ℝ}
    (a : Bound L H N σ τ g u) (h : u ≤ v) : Bound L H N σ τ g v := by
  obtain ⟨U,w,t⟩ := a
  exact ⟨U,w,fun V e => (t V e).trans (add_le_add_right h _)⟩

def Resolved (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N →
    ∀ (σ τ : ℕ → Bool), σ 0 = true ∨ τ 0 = true →
    ∀ g, Test L N C g → Bound L H N (stretch d σ) (stretch d τ) g (N*η)

theorem finite_height (he : sIh ≤ sIc) (L : ℕ) [NeZero L] (hh : 0 < H)
    (hc : 0 ≤ C) (hp : 0 < η) :
    ∀ᶠ d in atTop, ∀ᶠ N in atTop, Resolved L H d N C η := by
  obtain ⟨r,hr,hr',er⟩ := small_factor (4*H+4*(C+H*bulkP 0)) (half_pos hp)
  obtain ⟨k,hk,radius_err⟩ := choose_radius hc (half_pos hp)
  filter_upwards [sizes hr] with d hd
  obtain ⟨hd,good,rim⟩ := hd
  have w : 0 < (100:ℝ)*width d := by unfold width; positivity
  filter_upwards [eventually_ge_atTop k,kernel_small L hk w (mul_pos hr hr)] with N hn hs
  intro inst odd dvd σ τ sign g hg
  obtain ⟨n,eq⟩ := dvd
  obtain ⟨pos,le,_,_⟩ := radius hk hn
  apply (square_compare he hh odd (eq.trans (Nat.mul_comm _ _)) hd good sign
    pos le hr hr' hs hg).mono
  have b : 2*H*(rimFrac d+r) + 4*r*(C+H*bulkP 0) ≤ η/2 := by
    linarith only [er,mul_le_mul_of_nonneg_left rim (Nat.cast_nonneg (α := ℝ) H)]
  linarith only [radius_err N hn,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) N)]

end
end IceEntropy.Mesh
