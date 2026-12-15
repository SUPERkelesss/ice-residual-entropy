module

public import IceEntropy.CutTransfer
public import IceEntropy.ParityPaths

/-!
One even moment on a finite open seam controls a trace with a skew
insertion. The sign is chosen once, before packing the translates.
-/

@[expose] public section
namespace IceEntropy.SeamSensitivity
open Layers LayerToggles CutTransfer Finset
noncomputable section
variable {Q : Type*} [Fintype Q] [DecidableEq Q] {d : Offsets Q}
    {S T : Finset Q} {X Y : Mat Q} {c : ℂ}

theorem reversed (A : Window d) (X : Mat Q) :
    ((A.toggle true).op * X).trace = -((A.toggle false).op * X).trace := by
  unfold Matrix.trace
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  have h (z : Mask Q) : A.bit true z = A.bit false (change A.m z) := by
    have e : A.event true z ↔ A.event false (change A.m z) := by simp [Window.event]
    by_cases h₁ : A.event true z
    · simp [Window.bit,h₁,e.mp h₁]
    · simp [Window.bit,h₁,e.not.mp h₁]
  rw [Matrix.diag_apply,Matrix.diag_apply,TileAction.Toggle.row,TileAction.Toggle.row]
  simp only [Window.toggle,h,change_twice,← neg_sub (A.bit false u)
    (A.bit false (change A.m u)),neg_mul]

theorem forward (A : Window d) (hm : A.m = CutKernel.mask S) (X : Mat Q) :
    ((A.toggle false).op * X).trace = cf X A.T S true - cf X A.T S false := by
  classical
  rw [A.cut]
  simp only [Window.event, Window.blank, Bool.false_eq_true, ite_false, ite_true, cf, hm]

theorem realize (hc : ParityPaths.Connected d T) (hst : S ⊆ T) (he : Even S.card)
    (X : Mat Q) :
    ∃ (A : Window d) (back : Bool), A.T = T ∧
      ((A.toggle back).op * X).trace = |cf X T S true - cf X T S false| := by
  obtain ⟨A,rfl,hm⟩ := ParityPaths.exists_window hc S hst he
  have f := forward A (S := S) (funext hm) X
  rw [← f]
  rcases le_total 0 ((A.toggle false).op * X).trace with hp|hn
  · exact ⟨A,false,rfl,(abs_of_nonneg hp).symm⟩
  · exact ⟨A,true,rfl,(reversed A X).trans (abs_of_nonpos hn).symm⟩

theorem of_diff (hc : ParityPaths.Connected d T) (hst : S ⊆ T) (he : Even S.card)
    (h : FourierSheet.Rel X Y c) (hx : 0 < X.trace) (hy : ∀ x y, 0 ≤ Y x y)
    {k : ℕ} (hk : T.card ≤ k) {ε : ℝ} (heps : ε ≤ |diff Y T S|) :
    ∃ (A : Window d) (back : Bool), A.T = T ∧
      ε/2^k * X.trace ≤ ((A.toggle back).op * X).trace := by
  obtain ⟨A,back,hT,ht⟩ := realize hc hst he X
  refine ⟨A,back,hT,?_⟩
  rw [ht,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<2^k),mul_comm _ (2^k)]
  exact (mul_le_mul_of_nonneg_right heps hx.le).trans ((bound h hx hy hst).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (abs_nonneg _)))

end
end IceEntropy.SeamSensitivity
