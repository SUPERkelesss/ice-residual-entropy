module

public import IceEntropy.MeshRadius

/-! Quantitative finite-depth comparison for a torus of periods
N and L N with H N layers. One unit of macroscopic height is N
lattice steps. The parameter C controls the size and slope of g. -/

@[expose] public section
namespace IceEntropy.Mesh
open Prism ThermodynamicLimit SurfaceBlocks OpenRouting
open PairGraph (bulkP)
noncomputable section

abbrev Space (L N : ℕ) := Rect N (L*N)
abbrev X (L N : ℕ) := east N (L*N)
abbrev Y (L N : ℕ) := north N (L*N)

def Test (L N : ℕ) (C : ℝ) (g : Space L N → ℝ) :=
  (∀ p, |g p| ≤ N*C) ∧ Grad (X L N) (Y L N) C g

def Bound (L H N : ℕ) [NeZero L] [NeZero N] (σ τ : ℕ → Bool) (g : Space L N → ℝ) (e : ℝ) :=
  ∃ U : Flow (Space L N), Free (X L N) (Y L N) 1 σ (H*N) U ∧
    ∀ V : Flow (Space L N), Sealed (X L N) (Y L N) 1 τ (H*N) V →
      V.value τ (H*N) g ≤ U.value σ (H*N) g + e

variable {L H N n d l : ℕ} {σ τ : ℕ → Bool} {ε C r : ℝ}

private theorem error_eq (H N T d l : ℕ) (ε r C : ℝ) (ht : T*width d = H*N) :
    let s := (width d:ℝ)
    error T d ε r (N*C/s) (2*l*(C/s)) (C/s) =
      (N:ℝ)*(2*H*(rimFrac d+ε) + 4*r*(C+H*bulkP 0)) + (4*l+1)*C := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have eq : (T:ℝ)*width d = H*(N:ℝ) := by exact_mod_cast ht
  dsimp only [error]
  rw [show (T:ℝ) = H*(N:ℝ)/width d from (eq_div_iff w.ne').mpr eq]
  field_simp
  ring

theorem square_compare [NeZero L] [NeZero N] (he : sIh ≤ sIc) (hh : 0 < H)
    (odd : Odd N) (size : N = n*width d) (hd : 0 < d) (good : GoodSize d ε)
    (sign : σ 0 = true ∨ τ 0 = true)
    (hl : 0 < l) (hx : l ≤ N) (hr : 0 < r) (hr' : r ≤ 1)
    (small : 100*width d*(height N (L*N) l/l) ≤ r*r)
    {g : Space L N → ℝ} (hg : Test L N C g) :
    Bound L H N (stretch d σ) (stretch d τ) g
      ((N:ℝ)*(2*H*(rimFrac d+ε) + 4*r*(C+H*bulkP 0)) + (4*l+1)*C) := by
  have pL := NeZero.pos L
  have pn : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e,NeZero.ne N] at size)
  have w : (0:ℝ) < width d := by unfold width; positivity
  have hY : l ≤ L*N := hx.trans (Nat.le_mul_of_pos_left N pL)
  have c : Chart (X L N) (Y L N) (L*n*width d) := by
    rw [Nat.mul_assoc,← size]
    exact rect_chart odd (dvd_mul_left _ _)
  let f : Space L N → ℝ := fun z => g z / width d
  have b (p) : |f p| ≤ N*C/width d := by
    rw [show f p = g p/width d from rfl,abs_div,abs_of_pos w]
    exact div_le_div_of_nonneg_right (hg.1 _) w.le
  have grad : Grad (X L N) (Y L N) (C/width d) f := by
    intro z v hv
    unfold f
    rw [← sub_div,abs_div,abs_of_pos w]
    exact div_le_div_of_nonneg_right (hg.2 _ _ hv) w.le
  have u := uniform he (Nat.mul_pos hh pn) (Nat.mul_pos pL pn) hd good c sign b grad
    (has_kernel hl hx hY) (kernel_approx hl hx hY grad) hr hr' small
  have ht : H*n*width d = H*N := by rw [Nat.mul_assoc,← size]
  have e : magnify d f = g := by
    funext z
    exact mul_div_cancel₀ _ w.ne'
  rw [error_eq H N _ _ l _ _ _ ht,ht,e] at u
  exact u

end
end IceEntropy.Mesh
