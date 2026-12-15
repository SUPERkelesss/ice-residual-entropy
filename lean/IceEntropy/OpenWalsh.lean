module

public import IceEntropy.CutTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Walsh estimates on an open cut. Both marginal sums use the same
matrix, whose entries need not be nonnegative. -/

@[expose] public section
namespace IceEntropy.OpenWalsh
open Layers CutKernel CutTransfer Finset
noncomputable section

variable {Q : Type*} [DecidableEq Q] {T S : Finset Q} {F : Mask Q → ℝ} {C ε : ℝ}

def coeff (T : Finset Q) (F : Mask Q → ℝ) (S : Finset Q) : ℝ :=
  (∑ U ∈ T.powerset, F (mask U) * sign S (mask U)) / 2^T.card

theorem coeff_bound (hB : ∀ x, |F x| ≤ C) (T S : Finset Q) : |coeff T F S| ≤ C := by
  rw [coeff,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^T.card),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (x : Mask Q) : |sign S x| = 1 := by
    rw [sign,abs_prod]
    apply prod_eq_one
    intro p _
    cases x p <;> simp
  simp_rw [abs_mul,hs,mul_one]
  apply (sum_le_sum (fun U (_ : U ∈ T.powerset) => hB (mask U))).trans
  simp [card_powerset,mul_comm]

omit [DecidableEq Q] in
theorem kernel (T : Finset Q) (x y : Mask Q) :
    (∑ S ∈ T.powerset, sign S x * sign S y) =
      if ∀ p ∈ T, x p = y p then (2:ℝ)^T.card else 0 := by
  simp only [sign,← prod_mul_distrib,← prod_one_add]
  split
  · rename_i h
    rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    rw [h p hp]
    cases y p <;> norm_num
  · rename_i h
    push Not at h
    obtain ⟨p,hp,ne⟩ := h
    apply prod_eq_zero hp
    cases hx : x p <;> cases hy : y p <;> simp [hx,hy] at ne <;> norm_num

theorem inversion (hF : ∀ x y, (∀ p ∈ T, x p = y p) → F x = F y) (x : Mask Q) :
    (∑ S ∈ T.powerset, coeff T F S * sign S x) = F x := by
  let R := T.filter fun p => x p = true
  have hr : R ∈ T.powerset := mem_powerset.mpr (filter_subset _ _)
  have he (U : Finset Q) (hu : U ∈ T.powerset) :
      (∀ p ∈ T, mask U p = x p) ↔ U = R := by
    constructor
    · intro h
      ext p
      by_cases hp : p ∈ T
      · simp [R,hp,← h p hp,mask]
      · have hn : p ∉ U := fun h => hp (mem_powerset.mp hu h)
        simp [R,hp,hn]
    · rintro rfl p hp
      simp [mask,R,hp]
  simp only [coeff,div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff (by positivity)]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,kernel]
  rw [sum_eq_single_of_mem R hr]
  · have h := (he R hr).mpr rfl
    rw [ite_eq_left h,hF _ _ h]
  · intro U hu hn
    rw [ite_eq_right ((he U hu).not.mpr hn),mul_zero]

variable [Fintype Q] {Y : Mat Q}

theorem odd_zero (hy : ∀ x y, Y (fun p => !(x p)) (fun p => !(y p)) = Y x y)
    (T : Finset Q) (ho : Odd S.card) (s : Bool) : mom Y T S s = 0 := by
  let e : Equiv.Perm (Mask Q) := {
    toFun := fun x p => !(x p)
    invFun := fun x p => !(x p)
    left_inv := by intro x; funext p; simp
    right_inv := by intro x; funext p; simp }
  have hs (x : Mask Q) : sign S (e x) = -sign S x := by
    have h (p : Q) : (if e x p then (-1:ℝ) else 1) =
        -1 * (if x p then -1 else 1) := by
      cases hx : x p <;> simp [e,hx]
    simp only [sign,h]
    rw [prod_mul_distrib,prod_const,ho.neg_one_pow,neg_one_mul]
  have h : mom Y T S s = -mom Y T S s := by
    unfold mom openSum
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    have eq : (∀ p ∉ T, e x p = e y p) ↔ ∀ p ∉ T, x p = y p := by simp [e]
    have hm : Y (e x) (e y) = Y x y := hy x y
    rw [if_congr eq rfl rfl,hm]
    split <;> cases s <;> simp [obs,hs]
  linarith

theorem expansion (hF : ∀ x y, (∀ p ∈ T, x p = y p) → F x = F y) (Y : Mat Q) :
    openSum Y T (fun x y => F x - F y) / mass Y T =
      ∑ S ∈ T.powerset, coeff T F S * diff Y T S := by
  simp only [diff,← mul_div_assoc,← sum_div]
  congr 1
  simp only [mom,openSum,← sum_sub_distrib,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : ∀ p ∉ T, x p = y p
  · simp only [ite_eq_left he,obs,ite_true,Bool.false_eq_true,ite_false,← mul_sub,
      mul_left_comm (coeff T F _) (Y x y),← mul_sum]
    rw [← inversion hF x, ← inversion hF y]
    simp only [mul_sub,sum_sub_distrib]
  · simp [he]

theorem bound (hF : ∀ x y, (∀ p ∈ T, x p = y p) → F x = F y)
    (hB : ∀ x, |F x| ≤ C) (hm : 0 < mass Y T)
    (hy : ∀ x y, Y (fun p => !(x p)) (fun p => !(y p)) = Y x y)
    (he : 0 ≤ ε) (hd : ∀ S ⊆ T, Even S.card → |diff Y T S| ≤ ε) :
    |openSum Y T (fun x y => F x - F y) / mass Y T| ≤ 2^T.card * C * ε := by
  have check (S : Finset Q) (hs : S ∈ T.powerset) : |diff Y T S| ≤ ε := by
    rcases Nat.even_or_odd S.card with h|h
    · exact hd S (mem_powerset.mp hs) h
    · rw [diff,abs_div,abs_of_pos hm,div_le_iff₀ hm,odd_zero hy T h,odd_zero hy T h,
        sub_self,abs_zero]
      exact mul_nonneg he hm.le
  rw [expansion hF]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ T.powerset, C * ε := by
      apply sum_le_sum
      intro S hs
      rw [abs_mul]
      exact mul_le_mul (coeff_bound hB T S) (check S hs) (abs_nonneg _)
        ((abs_nonneg _).trans (hB (mask S)))
    _ = _ := by simp [card_powerset,mul_assoc]

end
end IceEntropy.OpenWalsh
