module

public import IceEntropy.OpenOpposite

/-! Consequence of equality in the entropy comparison. For any two
fixed initial sequences and any common bounded potential on a fixed
rectangle, the logarithmic moments of the two inward readings agree
in the limit over the exterior. The first sequence begins with +. -/

@[expose] public section
namespace IceEntropy.OpenSheets
open Finset Layers OpenRouting CutTransfer Real Filter FiniteRigidity ThermodynamicLimit
noncomputable section
variable {l m : ℕ}

def moment (s : Bool) (v : List Bool) (n l m : ℕ) (g : Side n → ℝ) :=
  action (graph (order (SideMap n) s v)) (wired v.length (SurfaceTests.patch n l m))
    ((SurfaceTests.patch n l m).image (foot v.length)) (lift v.length g)

def inward (s : Bool) (x : List Bool) (b : Bool) (y : List Bool) (n : ℕ) :=
  x ++ turn (b::y) ++ repeats ((s::x) ++ turn (b::y)) n

private theorem obs_bound {n : ℕ} {g : Side n → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hg : ∀ p ∈ SurfaceTests.patch n l m, |g p| ≤ A)
    (x : Mask (Side n)) :
    exp (-(l*m*A)) ≤ observable (SurfaceTests.patch n l m) g x ∧
      |observable (SurfaceTests.patch n l m) g x| ≤ exp (l*m*A) := by
  let T := SurfaceTests.patch n l m
  have h : |∑ p ∈ T, g p * centered (x p)| ≤ l*m*A := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ => A) fun p hp => ?_).trans ?_)
    · rw [abs_mul]
      have le : |centered (x p)| ≤ 1 := by cases x p <;> norm_num [centered]
      exact (mul_le_of_le_one_right (abs_nonneg _) le).trans (hg p hp)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast RectangularPatch.card_le (n+1) (n+1) l m) ha
  rw [observable,abs_of_pos (exp_pos _),exp_le_exp,exp_le_exp]
  exact abs_le.mp h

private theorem value_ge {n : ℕ} {F : Mask (Side n) → ℝ} {c : ℝ}
    (v : List Bool) (l m : ℕ) (s : Bool) (h : ∀ x, c ≤ F x) :
    c ≤ SurfaceTests.value v n l m F s := by
  have hm : 0 < mass (flow v n) (SurfaceTests.patch n l m) := mass_pos v n _
  rw [SurfaceTests.value,le_div_iff₀ hm,mul_comm,mass,openSum,openSum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  split
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left (by split <;> apply h)
      (WordBasis.y_nonnegative _ _ _ _ _)
  rw [zero_mul]

private theorem log_near {a b c ε : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    (he : 0 ≤ ε) (h : |a-b| ≤ c*ε) : |log a-log b| ≤ ε := by
  have one {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) (le : x-y ≤ c*ε) :
      log x-log y ≤ ε := by
    have yp := hc.trans_le hy
    rw [← log_div (hc.trans_le hx).ne' yp.ne']
    refine (log_le_sub_one_of_pos (div_pos (hc.trans_le hx) yp)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ yp]
    linarith only [le,mul_le_mul_of_nonneg_right hy he]
  exact abs_sub_le_iff.mpr ⟨one ha hb (abs_sub_le_iff.mp h).1,
    one hb ha (abs_sub_le_iff.mp h).2⟩

theorem equal_faces (he : sIh ≤ sIc) (hl : 0 < l) (hm : 0 < m)
    (x : List Bool) (b : Bool) (y : List Bool) {A ε : ℝ} (ha : 0 ≤ A) (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : Side n → ℝ, (∀ p ∈ SurfaceTests.patch n l m, |g p| ≤ A) →
      |moment true (inward true x b y n) n l m g -
        moment b (inward b y true x n) n l m g| ≤ ε := by
  let v := x ++ turn (b::y)
  let c := exp (-(l*m*A))
  have hc : 0 < c := exp_pos _
  filter_upwards [BulkRigidity.window he v hl hm (exp_pos (l*m*A)) (mul_pos hc hp)] with n hn
  intro g hg
  let T := SurfaceTests.patch n l m
  let F := observable T g
  have bd (z : Mask (Side n)) := obs_bound ha hg z
  have dep (u z : Mask (Side n)) (h : ∀ p ∈ T, u p = z p) : F u = F z := by
    exact congrArg exp (sum_congr rfl fun p h₁ => by rw [h p h₁])
  have gap := hn F dep (fun z => (bd z).2)
  have h := law (SideMap n) x b y n T g
  change log (SurfaceTests.value v n l m F true) = moment true (inward true x b y n) n l m g ∧
    log (SurfaceTests.value v n l m F false) = moment b (inward b y true x n) n l m g at h
  rw [← h.1,← h.2]
  apply log_near hc (value_ge v l m true (fun z => (bd z).1))
    (value_ge v l m false (fun z => (bd z).1)) hp.le
  rw [SurfaceTests.subtract]
  exact gap

end
end IceEntropy.OpenSheets
