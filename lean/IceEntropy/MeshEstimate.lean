module

public import IceEntropy.MeshMoment

/-! Uniform mesoscopic estimate between normalized finite face log
moments and the price on the isotropic mesh. Lateral size is sent
to infinity after fixing the mesh test. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism Filter Topology SurfaceBlocks OpenRouting
open PairGraph (domain Tilt bulkP)
noncomputable section

variable {L H N n d l : ℕ} {σ : ℕ → Bool} {ε C r η : ℝ}

private theorem allowance_eq (H N T d l : ℕ) (ε r C : ℝ) (ht : T*width d = H*N) :
    let s := (width d:ℝ)
    allowance T d ε r (N*C/s) (2*l*(C/s)) (C/s) =
      (N:ℝ)*(H*(rimFrac d+ε) + 2*r*(C+H*bulkP 0)) + (2*l+1)*C := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have eq : (T:ℝ)*width d = H*(N:ℝ) := by exact_mod_cast ht
  dsimp only [allowance]
  rw [show (T:ℝ) = H*(N:ℝ)/width d from (eq_div_iff w.ne').mpr eq]
  field_simp
  ring

theorem square_law [NeZero L] [NeZero N] (σ : ℕ → Bool) (hh : 0 < H)
    (odd : Odd N) (size : N = n*width d) (hd : 0 < d) (good : GoodSize d ε)
    (hc : 0 ≤ C) (he : 0 < η) (btop : CanSeal L H N C η)
    (hl : 0 < l) (hx : l ≤ N) (hr : 0 < r) (hr' : r ≤ 1)
    (small : 100*width d*(height N (L*N) l/l) ≤ r*r)
    {g : Space L N → ℝ} (hg : Test L N C g) :
    ∀ᶠ m in atTop, |readLaw (X L N) (Y L N) (stretch d σ) (H*N) (L*N) m g -
        action L H d N σ g| ≤
        (N:ℝ)*(H*(rimFrac d+ε) + 2*r*(C+H*bulkP 0)) + (2*l+1)*C + N*η + N*η := by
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
  have ht : H*n*width d = H*N := by rw [Nat.mul_assoc,← size]
  have hp : L*n*width d = L*N := by rw [Nat.mul_assoc,← size]
  have e : magnify d f = g := by
    funext z
    exact mul_div_cancel₀ _ w.ne'
  have q := mul_pos (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N) he
  have u := law_price σ (Nat.mul_pos hh pn) (Nat.mul_pos pL pn) hd good c b grad
    (has_kernel hl hx hY) (kernel_approx hl hx hY grad) hr hr' small
    (div_nonneg hc w.le) q q.le
  rw [allowance_eq H N _ _ l _ _ _ ht,ht,hp,e] at u
  apply u
  intro U a
  obtain ⟨V,v,t⟩ := btop hg a
  exact t.trans (add_le_add_left (v.le_price g) _)

def Tracks (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N →
    ∀ (σ : ℕ → Bool) (g : Space L N → ℝ), Test L N C g →
    ∀ᶠ m in atTop, |readLaw (X L N) (Y L N) (stretch d σ) (H*N) (L*N) m g -
        action L H d N σ g| ≤ N*η

theorem moment (L : ℕ) [NeZero L] (hc : 0 ≤ C) (he : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ d in atTop, ∀ᶠ N in atTop, Tracks L H d N C η := by
  have q : 0 < η/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,free_to_sealed L hc q] with H hh b
  obtain ⟨r,hr,hr',er⟩ := small_factor (2*H+2*(C+H*bulkP 0)) q
  obtain ⟨k,hk,radius_err⟩ := choose_radius hc q
  filter_upwards [sizes hr] with d hd
  obtain ⟨hd,good,rim⟩ := hd
  have w : 0 < (100:ℝ)*width d := by unfold width; positivity
  filter_upwards [eventually_ge_atTop k,kernel_small L hk w (mul_pos hr hr),b] with N hn hs bt
  intro inst odd dvd σ g hg
  obtain ⟨n,eq⟩ := dvd
  obtain ⟨pos,le,_,_⟩ := radius hk hn
  filter_upwards [square_law σ hh odd (eq.trans (Nat.mul_comm _ _)) hd good hc q bt pos le
    hr hr' hs hg] with m h
  have small : H*(rimFrac d+r) + 2*r*(C+H*bulkP 0) ≤ η/4 := by
    linarith only [er,mul_le_mul_of_nonneg_left rim (Nat.cast_nonneg (α := ℝ) H)]
  have z : 0 ≤ (↑(N/k):ℝ)*C := by positivity
  linarith only [h,z,radius_err N hn,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) N)]

end
end IceEntropy.Mesh
