module

public import IceEntropy.BulkRigidity

/-!
From the two physical entropy limits to exponential tests on finite
open windows. One is free to choose the period, observation region,
tilt and normalization at a fixed accuracy. Their sizes are not bounded
as the accuracy is increased. The last limit is in the surrounding torus.
-/

@[expose] public section
namespace IceEntropy.SurfaceTests

open Filter Topology FiniteRigidity BulkRigidity ThermodynamicLimit
open RectangularPatch CutTransfer Layers Real Finset
noncomputable section

def patch (n l m : ℕ) := rect (n+1) (n+1) l m

def value (v : List Bool) (n l m : ℕ) (F : Mask (Side n) → ℝ) (s : Bool) :=
  openSum (flow v n) (patch n l m) (fun x y => if s then F x else F y) /
    mass (flow v n) (patch n l m)

theorem subtract (v : List Bool) (n l m : ℕ) (F : Mask (Side n) → ℝ) :
    value v n l m F true - value v n l m F false =
      disparity v n (patch n l m) F := by
  unfold value disparity openSum
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp [mul_sub]

theorem positive_test (v : List Bool) (n l m : ℕ) (F : Mask (Side n) → ℝ) (s : Bool)
    (hp : ∀ x, 0 < F x) : 0 < value v n l m F s := by
  have hm := mass_pos v n (patch n l m)
  have hy : ∀ x y, 0 ≤ flow v n x y := WordBasis.y_nonnegative _ _ _
  have he : ∃ x y, (∀ p ∉ patch n l m, x p = y p) ∧ 0 < flow v n x y := by
    by_contra! h
    apply hm.not_ge
    refine sum_nonpos fun x _ => sum_nonpos fun y _ => ?_
    change (if ∀ p ∉ patch n l m, x p = y p then flow v n x y * 1 else 0) ≤ 0
    split
    · rename_i ha
      simpa only [mul_one] using h x y ha
    · exact le_rfl
  obtain ⟨x,y,he,hxy⟩ := he
  refine div_pos ?_ hm
  unfold openSum
  have p (x y : Mask (Side n)) : 0 < (if s then F x else F y) := by split <;> apply hp
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => ?_) ⟨x,mem_univ x,?_⟩
  · split
    · exact mul_nonneg (hy _ _) (p _ _).le
    · exact le_rfl
  · refine sum_pos' (fun j _ => ?_) ⟨y,mem_univ y,?_⟩
    · split
      · exact mul_nonneg (hy _ _) (p _ _).le
      · exact le_rfl
    · rw [ite_eq_left he]
      exact mul_pos hxy (p _ _)

/-- Two proposed actions are approximated simultaneously on opposite
faces. No equality or relation between them is included. -/
def Approximates (A B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (v : List Bool) (l m : ℕ) (C z : ℝ),
      0 < l ∧ 0 < m ∧ 0 < C ∧ 0 < z ∧
      ∃ᶠ n in atTop, ∃ F : Mask (Side n) → ℝ,
        (∀ x y, (∀ p ∈ patch n l m, x p = y p) → F x = F y) ∧
        (∀ x, 0 < F x ∧ |F x| ≤ C) ∧
        |log (value v n l m F true) / z - A| ≤ δ ∧
        |log (value v n l m F false) / z - B| ≤ δ

private theorem scale {x z A δ : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h : |log x/z-A| ≤ δ) :
    exp ((A-δ)*z) ≤ x ∧ x ≤ exp ((A+δ)*z) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [← le_log_iff_exp_le hx,← log_le_iff_le_exp hx,← le_div_iff₀ hz,← div_le_iff₀ hz]
  constructor <;> linarith

/-- No interchange of an unbounded exponential moment with a weak limit. -/
theorem equal {A B : ℝ} (heq : sIh ≤ sIc) (h : Approximates A B) : A = B := by
  by_contra hn
  let δ := |A-B|/4
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨v,l,m,C,z,hl,hm,hC,hz,hf⟩ := h δ hδ
  let d := max (exp ((A-δ)*z) - exp ((B+δ)*z))
    (exp ((B-δ)*z) - exp ((A+δ)*z))
  have hd : 0 < d := by
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · apply lt_max_of_lt_right
      rw [sub_pos,exp_lt_exp]
      apply mul_lt_mul_of_pos_right _ hz
      unfold δ
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · apply lt_max_of_lt_left
      rw [sub_pos,exp_lt_exp]
      apply mul_lt_mul_of_pos_right _ hz
      unfold δ
      rw [abs_of_pos (sub_pos.mpr hgt)]
      linarith
  obtain ⟨n,⟨F,hF,hb,hx,hy⟩,hw⟩ :=
    (hf.and_eventually (window heq v hl hm hC (half_pos hd))).exists
  have he := hw F hF (fun x => (hb x).2)
  change |disparity v n (patch n l m) F| ≤ d/2 at he
  rw [← subtract] at he
  obtain ⟨lx,ux⟩ := scale (positive_test _ _ _ _ _ true (fun x => (hb x).1)) hz hx
  obtain ⟨ly,uy⟩ := scale (positive_test _ _ _ _ _ false (fun x => (hb x).1)) hz hy
  obtain ⟨lo,hi⟩ := abs_le.mp he
  have hle : d ≤ d/2 := max_le (by linarith) (by linarith)
  linarith

theorem strict {A B : ℝ} (h : Approximates A B) (hne : A ≠ B) : sIc < sIh :=
  lt_of_not_ge fun heq => hne (equal heq h)

end
end IceEntropy.SurfaceTests
