module

public import IceEntropy.PrismPeriods

/-! Averages over complete horizontal periods become periodic in
the limit. We leave a growing margin at both ends, so Kirchhoff's
equations pass to the limit pointwise on the whole raw lattice. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology
open scoped BigOperators
noncomputable section

abbrev side (m : ℕ) := span m (m*m)
abbrev belt (m : ℕ) := band m (m*m)

theorem belt_ne {m : ℕ} (hm : 0 < m) : (belt m).Nonempty :=
  band_ne _ (Nat.mul_pos hm hm)

variable {P : ℕ}

theorem moved (hp : 0 < P) (p : Raw) :
    ∀ᶠ m in atTop, ∀ v ∈ belt m, move P v p ∈ square (side m*P) := by
  filter_upwards [eventually_ge_atTop p.1.natAbs,eventually_ge_atTop p.2.natAbs] with m h₁ h₂
  intro v hv
  have aux {a x : ℤ} (ha : (m:ℤ) ≤ a ∧ a < m+(↑(m*m):ℤ)) (hx : x.natAbs ≤ m) :
      0 ≤ x + a*P ∧ x + a*P < (↑(side m*P):ℤ) := by
    have h := Nat.le_mul_of_pos_right m hp
    have b := mul_le_mul_of_nonneg_right ha.1 (Int.natCast_nonneg P)
    have c := mul_lt_mul_of_pos_right ha.2 (by omega : (0:ℤ) < P)
    rw [side,span,Nat.add_mul, Nat.cast_add]
    rw [← Nat.cast_add,← Nat.cast_mul] at c
    rw [← Nat.cast_mul] at b
    omega
  exact mem_square.mpr ⟨aux (mem_band.mp hv).1 h₁,aux (mem_band.mp hv).2 h₂⟩

def fold (P m : ℕ) (f : Raw → ℝ) (p : Raw) := 𝔼 v ∈ belt m, f (move P v p)

theorem telescope (a : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Ico a (a+n), (f (i+1)-f i)) = f (a+n)-f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Ico a (a+↑(n+1)) = insert (a+n) (Ico a (a+n)) := by
      ext i; simp; omega
    rw [e,sum_insert (by simp),ih,Nat.cast_succ,← add_assoc]
    ring

private theorem strip_bound (m : ℕ) (hm : 0 < m) (f : ℤ → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |𝔼 i ∈ Ico (m:ℤ) (m+↑(m*m)), (f (i+1)-f i)| ≤ 1 / (↑(m*m):ℝ) := by
  rw [expect_eq_sum_div_card,telescope,abs_div,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,
    abs_of_nonneg (show 0 ≤ (↑(m*m):ℝ) by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (h _).1 |>.trans (h _).2,
    sub_le_self _ (h _).1 |>.trans (h _).2⟩

theorem fold_drift (P : ℕ) {m : ℕ} (hm : 0 < m) {f : Raw → ℝ} (h : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (p v : Raw) (hv : v = (1,0) ∨ v = (0,1)) :
    |fold P m f (move P v p) - fold P m f p| ≤ 1 / (↑(m*m):ℝ) := by
  simp only [fold,← expect_sub_distrib,move_comp,belt,band,expect_product]
  have ne : (Ico (m:ℤ) (m+↑(m*m))).Nonempty := ⟨m,by simp; positivity⟩
  rcases hv with rfl|rfl
  · rw [expect_comm]
    apply (abs_expect_le _ _).trans
    refine expect_le ne fun i _ => ?_
    simpa only [Prod.mk_add_mk,add_zero] using
      strip_bound m hm (fun j => f (move P (j,i) p)) (fun _ => h _)
  apply (abs_expect_le _ _).trans
  refine expect_le ne fun i _ => ?_
  simpa only [Prod.mk_add_mk,add_zero] using
    strip_bound m hm (fun j => f (move P (i,j) p)) (fun _ => h _)

theorem Cycle.of_axes {E : Type*} {f : Raw → E}
    (h : ∀ v, v = (1,0) ∨ v = (0,1) → ∀ p, f (move P v p) = f p) : Cycle P f := by
  have iter (v : Raw) (hv : v = (1,0) ∨ v = (0,1)) (j : ℤ) (p : Raw) :
      f (move P (j • v) p) = f p := by
    induction j using Int.induction_on with
    | zero => simp [move]
    | succ i ih =>
      rw [add_smul,one_smul,add_comm _ v,← move_comp,h v hv,ih]
    | pred i ih =>
      rw [← h v hv,move_comp,sub_smul,one_smul,add_sub_cancel,ih]
  rintro ⟨a,b⟩ p
  rw [show (a,b) = a • ((1,0) : Raw) + b • ((0,1) : Raw) by ext <;> simp,
    ← move_comp,iter _ (.inl rfl),iter _ (.inr rfl)]

theorem cycle_limit {N : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    {u : ℕ → Raw → ℝ} (bound : ∀ i p, 0 ≤ u i p ∧ u i p ≤ 1)
    {f : Raw → ℝ} (lim : ∀ p, Tendsto (fun i => fold P (N i) (u i) p) atTop (𝓝 (f p))) :
    Cycle P f := by
  apply Cycle.of_axes
  intro v hv p
  have l := ((lim (move P v p)).sub (lim p)).abs
  have s : Tendsto (fun i => 1 / (↑(N i*N i):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono' atTop (by
        filter_upwards [grow.eventually (eventually_gt_atTop 0)] with i hi
        exact Nat.le_mul_of_pos_right _ hi) grow))
  have le := le_of_tendsto_of_tendsto l s
    ((grow.eventually (eventually_gt_atTop 0)).mono fun i hi => fold_drift P hi (bound i) p v hv)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

end
end IceEntropy.Prism
