module

public import IceEntropy.AngularRays
public import IceEntropy.CornerScaling

/-! PC §5. A directed cover selects a single factorial scale for the
whole top edge of the comparison rectangle. -/

@[expose] public section
namespace IceEntropy.CornerBarrier
open CornerScaling AngularRays Filter Set
noncomputable section

variable {H : Height}

def profile (H : Height) (x : ℝ) := limitHeight H x 1

def Horizontal (H : Height) : Prop := ∀ z, 0 ≤ z → Slopes (fun x => H x z)

structure Charts (h : ℝ → ℝ) : Prop where
  left : ∀ x z, 0 < x → x < z → -x/2 - h (-x) < 1 → Angular h (-z) (-x)
  right : ∀ x z, 0 < x → x < z → -h x < 1 → Angular h x z
  center : -h 0 < 1 → ∃ r : ℝ, 0 < r ∧ Angular h (-r) r

def Barrier (H : Height) (τ : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 4 → H (τ*x) τ ≤ τ * (min (x/2) 0 - 47/48)

theorem scaled_slopes (hs : Horizontal H) (m : ℕ) (hm : 0 < m) :
    Slopes (fun x => dilation H m x 1) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  intro x y hxy
  obtain ⟨lo,hi⟩ := hs (1/m) (by positivity) _ _ (div_le_div_of_nonneg_right hxy hp.le)
  unfold dilation
  rw [← mul_sub]
  refine ⟨mul_nonneg hp.le lo, (mul_le_mul_of_nonneg_left hi hp.le).trans ?_⟩
  rw [← mul_div_assoc, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']

theorem profile_eq (hd : Decreasing H) (hb : LocalCorner H) (hs : Horizontal H)
    (ha : Charts (profile H)) : ∀ x, profile H x = min (x/2) 0 - 1 := by
  have hc := convergence hd hb
  refine AngularRays.full_drop ?_ (fun x => limit_bounds hc hb x 1 zero_le_one)
    ha.left ha.right ha.center
  intro x y hxy
  have ht := (hc y 1 zero_le_one).sub (hc x 1 zero_le_one)
  have bounds (n : ℕ) := scaled_slopes hs _ (Nat.factorial_pos n) x y hxy
  exact ⟨ge_of_tendsto ht (.of_forall fun n => (bounds n).1),
    le_of_tendsto ht (.of_forall fun n => (bounds n).2)⟩

theorem eventual_barrier (hd : Decreasing H) (hb : LocalCorner H) (hs : Horizontal H)
    (ha : Charts (profile H)) :
    ∀ᶠ n : ℕ in atTop, Barrier H (1 / (Nat.factorial n : ℝ)) := by
  let U := fun n : ℕ => {x : ℝ | dilation H (Nat.factorial n) x 1 < min (x/2) 0 - 47/48}
  have ho (n : ℕ) : IsOpen (U n) := by
    exact isOpen_lt (continuous_height (scaled_slopes hs _ (Nat.factorial_pos n)))
      (((continuous_id.div_const 2).min continuous_const).sub continuous_const)
  have mono : Monotone U := by
    intro i j hij x hx
    exact lt_of_le_of_lt (hd x 1 zero_le_one _ _ (Nat.factorial_pos i)
      (Nat.factorial_pos j) (Nat.factorial_dvd_factorial hij)) hx
  have cover : Icc (-4 : ℝ) 4 ⊆ ⋃ n, U n := by
    intro x _
    have h : profile H x < min (x/2) 0 - 47/48 := by
      rw [profile_eq hd hb hs ha x]
      linarith
    exact mem_iUnion.mpr (((convergence hd hb x 1 zero_le_one).eventually_lt_const h).exists)
  obtain ⟨i,hi⟩ := isCompact_Icc.elim_directed_cover U ho cover mono.directed_le
  filter_upwards [eventually_ge_atTop i] with n hn
  intro x hx
  have hp : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have h : dilation H (Nat.factorial n) x 1 < min (x/2) 0 - 47/48 :=
    mono hn (hi (abs_le.mp hx))
  unfold dilation at h
  rw [one_div, inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
  simpa only [one_div] using h.le

theorem small_barrier (hd : Decreasing H) (hb : LocalCorner H) (hs : Horizontal H)
    (ha : Charts (profile H)) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < 1 / (Nat.factorial n : ℝ) ∧
      1 / (Nat.factorial n : ℝ) < ε ∧ Barrier H (1 / (Nat.factorial n : ℝ)) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp factorial_tendsto_atTop
  obtain ⟨n,hn,h⟩ := ((ht.eventually_lt_const he).and (eventual_barrier hd hb hs ha)).exists
  exact ⟨n,one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos n),hn,h⟩

theorem plane_bound {τ : ℝ} (ht : 0 < τ) (hb : Barrier H τ)
    (y : ℝ) (hy : |y| ≤ 4*τ) : H y τ ≤ CornerDrop.plane τ y τ := by
  have hx : |y/τ| ≤ 4 := by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact hy
  have h := hb (y/τ) hx
  rw [mul_div_cancel₀ _ ht.ne', mul_sub, mul_min_of_nonneg _ _ ht.le, mul_zero,
    ← mul_div_assoc, mul_div_cancel₀ _ ht.ne', mul_comm τ (47/48)] at h
  exact h.trans (CornerDrop.top τ y)

end
end IceEntropy.CornerBarrier
