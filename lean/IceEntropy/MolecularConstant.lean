module

public import IceEntropy.BulkRigidity

/-! Configuration constants with the actual number of oxygen sites in the exponent.
The common sequence index only selects the three independent side lengths. -/

@[expose] public section
namespace IceEntropy.MolecularConstant
open PhysicalBoxes ClosedIce ThermodynamicLimit TorusGeometry Filter Topology
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D] (P : Pattern D)

/-- The zero transverse sizes are dummy values, eventually absent along every exhaustion. -/
def root (a b h : ℕ) : ℝ :=
  if ha : a = 0 then 0 else if hb : b = 0 then 0 else
    letI : NeZero a := ⟨ha⟩
    letI : NeZero b := ⟨hb⟩
    ((network (graph P a b h)).count : ℝ) ^
      ((1 : ℝ) / Fintype.card (Bool × Site D a b h))

theorem root_eq (a b h : ℕ) [NeZero a] [NeZero b] :
    root P a b h = ((network (graph P a b h)).count : ℝ) ^
      ((1 : ℝ) / Fintype.card (Bool × Site D a b h)) := by
  rw [root, dite_eq_right (NeZero.ne a), dite_eq_right (NeZero.ne b)]

omit [DecidableEq D] in
theorem vertices (a b h : ℕ) [NeZero a] [NeZero b] :
    Fintype.card (Bool × Site D a b h) = 2 * Fintype.card D * a * b * h := by
  simp only [Site, Q, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
  ring

theorem root_eq_exp_rate (a b h : ℕ) [NeZero a] [NeZero b] :
    root P a b h = Real.exp (BoxRates.rate P a b h) := by
  have hp : (0 : ℝ) < (network (graph P a b h)).count :=
    Nat.cast_pos.mpr (TorusCount.count_pos _)
  rw [root_eq, vertices, Real.rpow_def_of_pos hp, BoxRates.rate_eq]
  push_cast
  rw [mul_one_div]

variable [Nonempty D]

theorem tendsto_root (A B H : ℕ → ℕ) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hH : Tendsto H atTop atTop) :
    Tendsto (fun n => root P (A n) (B n) (H n)) atTop (𝓝 (Real.exp (entropy P))) := by
  apply ((valid P).2 A B H hA hB hH).rexp.congr'
  filter_upwards [hA.eventually (eventually_gt_atTop 0),
    hB.eventually (eventually_gt_atTop 0)] with n ha hb
  let : NeZero (A n) := ⟨ha.ne'⟩
  let : NeZero (B n) := ⟨hb.ne'⟩
  exact (root_eq_exp_rate P _ _ _).symm

theorem tendsto_count (A B H : ℕ → ℕ) [∀ n, NeZero (A n)] [∀ n, NeZero (B n)]
    (hA : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop) (hH : Tendsto H atTop atTop) :
    Tendsto (fun n => ((network (graph P (A n) (B n) (H n))).count : ℝ) ^
      ((1 : ℝ) / Fintype.card (Bool × Site D (A n) (B n) (H n))))
      atTop (𝓝 (Real.exp (entropy P))) :=
  (tendsto_root P A B H hA hB hH).congr' (Eventually.of_forall fun _ => root_eq P _ _ _)

theorem weak : HexGeCubic (Real.exp sIh) (Real.exp sIc) :=
  Real.exp_le_exp.mpr BulkRigidity.weak

theorem strict (h : sIc < sIh) :
    ¬ HexCubicEntropyEquality (Real.exp sIh) (Real.exp sIc) :=
  (Real.exp_lt_exp.mpr h).ne'

end
end IceEntropy.MolecularConstant
