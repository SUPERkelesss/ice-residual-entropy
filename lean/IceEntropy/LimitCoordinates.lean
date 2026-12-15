module

public import IceEntropy.CornerScaling
public import IceEntropy.PlaneGradient

@[expose] public section
namespace IceEntropy.LimitCoordinates
open CornerScaling PlaneGradient LogGeometry AngularDomination Filter Set
noncomputable section

def Bounds (a b : ℝ) (H : Height) : Prop :=
  (∀ x y z, 0 ≤ z → |H x z - H y z| ≤ a * |x-y|) ∧
  (∀ x z t, 0 ≤ z → 0 ≤ t → |H x z - H x t| ≤ b * |z-t|)

def extend (H : Height) (p : P) := H p.1 (max p.2 0)

variable {H U : Height} {a b : ℝ}

private theorem scale {n x y c X Y : ℝ} (hn : 0 < n)
    (h : |X-Y| ≤ c * |x/n-y/n|) : |n*X-n*Y| ≤ c * |x-y| := by
  rw [← mul_sub, abs_mul, abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left h hn.le).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_pos hn]
  field_simp

theorem Bounds.dilate (h : Bounds a b H) {n : ℕ} (hn : 0 < n) :
    Bounds a b (dilation H n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨fun x y z hz => scale hp (h.1 _ _ _ (div_nonneg hz hp.le)),
    fun x z t hz ht => scale hp (h.2 _ _ _ (div_nonneg hz hp.le) (div_nonneg ht hp.le))⟩

theorem Bounds.limit (h : Bounds a b H) (hc : Converges H U) : Bounds a b U := by
  constructor
  · intro x y z hz
    apply le_of_tendsto ((hc x z hz).sub (hc y z hz)).abs
    exact Eventually.of_forall fun n => (h.dilate (Nat.factorial_pos n)).1 x y z hz
  · intro x z t hz ht
    apply le_of_tendsto ((hc x z hz).sub (hc x t ht)).abs
    exact Eventually.of_forall fun n => (h.dilate (Nat.factorial_pos n)).2 x z t hz ht

theorem Bounds.horizontal (h : Bounds a b H) (x y z : ℝ) :
    |extend H (x,z) - extend H (y,z)| ≤ a * |x-y| :=
  h.1 x y _ (le_max_right z 0)

theorem Bounds.vertical (h : Bounds a b H) (hb : 0 ≤ b) (x z t : ℝ) :
    |extend H (x,z) - extend H (x,t)| ≤ b * |z-t| := by
  refine (h.2 x _ _ (le_max_right z 0) (le_max_right t 0)).trans
    (mul_le_mul_of_nonneg_left ?_ hb)
  simpa [Real.dist_eq] using (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul z t

theorem Bounds.local_lip (h : Bounds a b H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LocallyLipschitz (extend H) :=
  PlaneGradient.locally ha hb h.horizontal (h.vertical hb)

theorem Bounds.range (h : Bounds a b H) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : P) :
    slope (extend H) p ∈ rect a b :=
  PlaneGradient.slope_mem ha hb h.horizontal (h.vertical hb) p

theorem Bounds.ray (h : Bounds a b H) (ha : 0 ≤ a) (hb : 0 ≤ b) : RayContinuous H := by
  intro x z hz
  have hc : Continuous (fun r : ℝ => extend H (r*x,r*z)) :=
    (h.local_lip ha hb).continuous.comp
      ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))
  apply hc.continuousOn.congr
  intro r hr
  simp [extend, max_eq_left (mul_nonneg (le_of_lt (mem_Ioi.mp hr)) hz)]

theorem Bounds.lip (h : Bounds a b H) (ha : 0 ≤ a) :
    LipschitzWith ⟨a,ha⟩ (fun x => H x 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact h.1 x y 1 zero_le_one

end
end IceEntropy.LimitCoordinates
