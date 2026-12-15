module

public import IceEntropy.CornerScaling
import Mathlib.Tactic.Ring

/-! From strip comparison to monotonicity of the dilated positive tent. -/

@[expose] public section
namespace IceEntropy.TentOrder
open CornerScaling Set
noncomputable section

def bottom (a x : ℝ) := max (min (x/2) (2*a-x/2)) 0

def StripComparison (a : ℝ) (H : Height) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m ∣ n →
    (∀ x ∈ Icc 0 (4*a*m), dilation H m x 0 ≤ dilation H n x 0) →
    (∀ z, 0 ≤ z → dilation H m 0 z ≤ dilation H n 0 z ∧
      dilation H m (4*a*m) z ≤ dilation H n (4*a*m) z) →
    ∀ x ∈ Icc 0 (4*a*m), ∀ z, 0 ≤ z → dilation H m x z ≤ dilation H n x z

variable {a : ℝ} {H : Height} (ha : 0 < a) (ht : ∀ x, H x 0 = bottom a x)
  (hn : ∀ x z, 0 ≤ z → 0 ≤ H x z) (hu : ∀ x z, 0 ≤ z → H x z ≤ H x 0)

private theorem half_max (x : ℝ) : max (x/2) 0 = max x 0 / 2 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : x/2 ≤ 0), zero_div]
  · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ x/2)]

include ha ht in
theorem local_bottom : ∃ r : ℝ, 0 < r ∧ ∀ x, |x| < r → H x 0 = max x 0 / 2 := by
  refine ⟨2*a, by positivity, fun x hx => ?_⟩
  rw [ht, bottom, min_eq_left (by linarith [(abs_lt.mp hx).2] : x/2 ≤ 2*a-x/2), half_max]

include ht hu in
theorem upper : ∀ x z, 0 ≤ z → H x z ≤ max x 0 / 2 := by
  intro x z hz
  apply (hu x z hz).trans
  rw [ht, bottom, ← half_max]
  exact max_le_max (min_le_left _ _) le_rfl

include ht in
theorem scaled_bottom (m : ℕ) (hm : 0 < m) (x : ℝ) :
    dilation H m x 0 = bottom (a*m) x := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [dilation, zero_div, ht, bottom, bottom, mul_max_of_nonneg _ _ hp.le,
    mul_zero, mul_min_of_nonneg _ _ hp.le, mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne']
  ring_nf

include ha ht hn hu in
theorem decreasing (cmp : StripComparison a H) : Decreasing (-H) := by
  intro x z hz m n hm hn' hmn
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hq : (0:ℝ) < n := by exact_mod_cast hn'
  have hle : (m:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn' hmn
  have bottom_le (y : ℝ) (_ : y ∈ Icc 0 (4*a*m)) :
      dilation H m y 0 ≤ dilation H n y 0 := by
    rw [scaled_bottom ht m hm, scaled_bottom ht n hn', bottom, bottom]
    exact max_le_max (min_le_min le_rfl (by nlinarith)) le_rfl
  have out (y t : ℝ) (ht' : 0 ≤ t) (hy : y ≤ 0 ∨ 4*a*m ≤ y) :
      dilation H m y t ≤ dilation H n y t := by
    have hl : dilation H m y t ≤ dilation H m y 0 := by
      rw [dilation, dilation, zero_div]
      exact mul_le_mul_of_nonneg_left (hu _ _ (div_nonneg ht' hp.le)) hp.le
    have hr : 0 ≤ dilation H n y t :=
      mul_nonneg hq.le (hn _ _ (div_nonneg ht' hq.le))
    apply hl.trans
    rw [scaled_bottom ht m hm, bottom]
    apply le_trans _ hr
    refine max_le ?_ le_rfl
    rcases hy with hy|hy
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have ends := fun t ht' => And.intro (out 0 t ht' (.inl le_rfl))
    (out (4*a*m) t ht' (.inr le_rfl))
  have h : dilation H m x z ≤ dilation H n x z := by
    by_cases hx : x ∈ Icc 0 (4*a*m)
    · exact cmp m n hm hn' hmn bottom_le ends x hx z hz
    · apply out x z hz
      exact or_iff_not_imp_left.mpr fun h => le_of_not_ge fun g => hx ⟨(lt_of_not_ge h).le,g⟩
  simpa only [dilation, Pi.neg_apply, mul_neg, neg_le_neg_iff] using
    (show -(dilation H n x z) ≤ -(dilation H m x z) from neg_le_neg h)

end
end IceEntropy.TentOrder
