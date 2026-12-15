module

public import IceEntropy.FastTube
public import IceEntropy.FastVertical

/-! A bridge to the constant normal trace of depth at most one period. Taking only a small fraction of a period makes the coarse cost bound sufficient. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem attach (a : Interior B g h) {f : ZMod N → ℝ} (hf : half f) (e : (𝔼 x, f x) = B)
    (hm : 0 < m) (small : N*spread f B ≤ m*(1/8:ℝ)) :
    ∃ V, Scalar up m B V ∧ V.b 0 = f ∧ ∀ x, V.b m x = B := by
  have z : (𝔼 x, (f x-B)) = 0 := by rw [expect_sub_distrib,Fintype.expect_const,e,sub_self]
  obtain ⟨j,b,d⟩ := solve z hm small
  let V := link m f j B g
  have o : V.b 0 = f := by ext x; simp [V,link]
  have mb : 0 < (m:ℝ) := by positivity
  refine ⟨V,⟨⟨?_,?_,by rw [o]; exact hf⟩,by rw [o]; exact e⟩,o,?_⟩
  · intro k _ x
    have zero (q : ZMod N → ℝ) : diff 0 q x = 0 := by simp [diff]
    simp only [V,link,d,zero,Nat.cast_add,Nat.cast_one]
    ring
  · intro k hk x
    have l : (↑(k+1):ℝ)/m ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) mb.le
    have u : |V.b (k+1) x| ≤ 1/2 := by
      have e' : (0:ℝ) ≤ ↑(k+1)/m := by positivity
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg e']
      exact (add_le_add (mul_le_mul_of_nonneg_left (hf x) (sub_nonneg.mpr l))
        (mul_le_mul_of_nonneg_left a.bound e')).trans_eq (by ring)
    have q : |resting true B g| ≤ 1/4 := rest_small a.bound (a.rho true)
    refine marks_mem.mpr ⟨u,q.trans (by norm_num),?_⟩
    change |resting true B g-V.b (k+1) x|+|j x| ≤ 1
    linarith only [abs_sub (resting true B g) (V.b (k+1) x),u,q,b x]
  intro x
  simp [V,link,div_self mb.ne']

theorem short_return (g : ℝ) (he : 0 < ε) :
    ∃ u > 0, ∀ᶠ N in atTop, ∀ [NeZero N] {B h : ℝ} {f : ZMod N → ℝ},
      Interior B g h → half f → (𝔼 x, f x) = B → spread f B ≤ u →
      ∃ m ≤ N, ∃ V, Scalar up m B V ∧ V.b 0 = f ∧ (∀ x, V.b m x = B) ∧
        excess V up m B g ≤ ε := by
  obtain ⟨R,p⟩ := exists_nat_gt (2*(bulkP 0+|g|)/ε)
  have rp : 0 < (R:ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) (add_nonneg bulk_nonneg (abs_nonneg _))) he.le) p
  have hr := Nat.cast_pos.mp rp
  refine ⟨1/(16*R:ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with N n
  intro inst B h f a hf e d
  let m := N/R
  have hm : 0 < m := Nat.div_pos n hr
  have c : (N:ℝ) ≤ 2*(m:ℝ)*R := by
    have l : N < (m+1)*R := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self m)
    exact_mod_cast l.le.trans (Nat.mul_le_mul_right R (by omega : m+1 ≤ 2*m))
  have s : N*spread f B ≤ m*(1/8:ℝ) := by
    apply (mul_le_mul_of_nonneg_left d (res_pos N).le).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [c]
  obtain ⟨V,v,b,t⟩ := attach a hf e hm s
  refine ⟨m,Nat.div_le_self _ _,V,v,b,t,(excess_bound v a.bound g).trans ?_⟩
  rw [div_le_iff₀ (res_pos N)]
  have b' : (m:ℝ)*R ≤ N := by exact_mod_cast Nat.div_mul_le_self N R
  have l := (div_lt_iff₀ he).mp p
  linarith only [mul_le_mul_of_nonneg_left b' he.le,mul_le_mul_of_nonneg_left l.le
    (Nat.cast_nonneg (α := ℝ) m)]

end
end IceEntropy.Fast
