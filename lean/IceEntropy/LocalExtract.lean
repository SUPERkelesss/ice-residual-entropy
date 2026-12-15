module

public import IceEntropy.LocalLeak
public import IceEntropy.LocalExchange

/-! Extraction of a scalar competitor from a three-dimensional optimizer, with the exact background mean and a free upper boundary. -/

@[expose] public section
namespace IceEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {A N H T : ℕ} [NeZero A] [NeZero N] {σ : ℕ → Bool}
  {U : Flow (Space (A^11) N)} {V : Flow (ZMod N)}
  {w : ZMod (A^11*N) → ℝ} {r c g K B : ℝ} {δ : ℝ}

structure Scalar (σ : ℕ → Bool) (t : ℕ) (B : ℝ) (V : Flow (ZMod N)) : Prop where
  free : Free 1 0 1 σ t V
  mean : (𝔼 x, V.b 0 x) = B

theorem Trial.scalar {t : ℕ} (a : Trial σ t B r V) : Scalar σ t B V :=
  ⟨a.free,a.mean⟩

theorem Scalar.mass {t k : ℕ} (v : Scalar σ t B V) (h : k ≤ t) : (𝔼 x, V.b k x) = B :=
  (v.free.div.mass h).trans v.mean

namespace Room
variable (a : Room A H N r K c g δ w)
  (u : Sealed (X (A^11) N) (Y (A^11) N) 1 σ T U)
  (h : H*N ≤ T) (hb : |B| ≤ 1/2-r)
  (good : deviation w (coarse (U.b 0)) B ≤ area w*δ)

include a in
theorem boundary : ↑(H*N)*gap (slide 1 w) w ≤ area w*δ := by
  have b : (H:ℝ) ≤ (A:ℝ)^4 := by
    simpa using (div_le_iff₀ (pow_pos (res_pos A) _)).mp (a.height.trans a.tiny)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (gap_nonneg _ _)) a.rim
  push_cast
  exact mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)

include a u h hb good in
theorem extract (e : 5*δ ≤ r^2) :
    ∃ Z, Scalar σ (H*N) B Z ∧
      (∀ x, |Z.b 0 x - across w (U.b 0) x| ≤ r+2*δ) ∧
      area w * slice N 1 Z σ (H*N) g ≤
        slice N (vertical N w) (process A r U) σ (H*N) g + area w*(2*r*bill H g) := by
  have hr := a.scales.pos
  have rl : r ≤ 1 := by linarith only [a.scales.tiny]
  have s := a.scales.valid u
  have d := a.start u (hb.trans (sub_le_self _ hr.le)) good
  let S := process A r U
  let V := back w S B r
  have bd (k : ℕ) (hk : k ≤ H*N) (x) : |V.b k x| ≤ 1/2 :=
    back_bound hr rl hb e (offset_bound a.region s.ok d a.boundary hk h x)
  have v : V.Admits σ (H*N) := by
    intro k hk x
    refine marks_mem.mpr ⟨bd _ hk _,by change |(0:ℝ)| ≤ _; norm_num,?_⟩
    change |orient (σ k) (0:ℝ)-V.b (k+1) x| + |(0:ℝ)| ≤ 1
    cases σ k <;> simp <;> exact (bd _ hk _).trans (by norm_num)
  have o := section_ok a.region (s.toFree.cut h).ok
  have y : ∀ x, |(sectionFlow w S).b 0 x| ≤ 1/2 := a.region.bound s.base
  refine ⟨repair w S B r,⟨⟨repair_div (s.toFree.cut h).div w B hr,blend_ok o v hr.le rl,
    blend_base y (bd 0 (Nat.zero_le _)) hr.le rl⟩,repair_mean _ _ _ hr⟩,?_,?_⟩
  · intro x
    exact (abs_sub_le _ (across w (S.b 0) x) _).trans
      (add_le_add (blend_near y (bd 0 (Nat.zero_le _)) hr.le x) (a.average u x))
  refine (mul_le_mul_of_nonneg_left (slice_fee o v hr.le rl g) a.region.pos.le).trans ?_
  rw [mul_add]
  exact add_le_add_left (section_cost a.region s.ok h g) _

end Room

end
end IceEntropy.Localize
