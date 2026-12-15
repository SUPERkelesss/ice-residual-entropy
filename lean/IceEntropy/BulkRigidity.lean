module

public import IceEntropy.ThermodynamicLimit
public import IceEntropy.FiniteRigidity

/-!
A consequence of non-strictness for the two actual three-dimensional
entropy limits. This proof uses only finite counting and matrix estimates
before the last passage to the limit. No hypotheses about infinite Gibbs
states, boundary decay, or gaps of finite matrices are needed.
-/

@[expose] public section
namespace IceEntropy.BulkRigidity
open PhysicalBoxes ThermodynamicLimit BoxRates FiniteRigidity RectangularPatch
open Filter Topology TorusRates CutTransfer
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem cubic_limit (v : List Bool) :
    Tendsto (fun n => cubicRate (SideMap n) (WordRates.height v n)) atTop (𝓝 sIc) := by
  have hn : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hl : Tendsto (fun n => WordRates.height v n + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n+1) _ hn
    intro n
    rw [WordRates.height_succ]
    exact Nat.le_mul_of_pos_left _ (by simp)
  exact ((valid ic).2 _ _ _ hn hn hl).congr' (Eventually.of_forall fun _ => ic_rate _ _ _)

theorem hex_limit : Tendsto (fun n => hexRate (SideMap n) n) atTop (𝓝 sIh) := by
  have hn : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact ((valid ih).2 _ _ _ hn hn hn).congr' (Eventually.of_forall fun _ => ih_rate _ _ _)

/-- A finite-size form of the norm comparison, in the original arrow
normalization. The height in the alternating box is twice as large. -/
theorem finite_le {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (d : Layers.Offsets Q) (r : ℕ) :
    cubicRate d r ≤ hexRate d r + Real.log 2 / (2*((r:ℝ)+1)) := by
  have h : LocalTrace.total (Layers.localWeight ColorVertex.w d) (r+1) ≤
      (Fintype.card (Layers.Mask Q):ℝ) * Real.exp (upper d r)^(r+1) :=
    (SeamPressure.trace_le (TorusCount.matrix d ^ (r+1))).trans
      (mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le d r) _)) (by positivity))
  have he := Real.log_le_log (total_pos d r) h
  rw [← Real.exp_nat_mul,Real.log_mul (by positivity) (by positivity), Real.log_exp] at he
  have hs := div_le_div_of_nonneg_right he (volume_pos Q r).le
  rw [lower_eq,upper_eq] at hs
  linarith

theorem weak : sIc ≤ sIh := by
  have hc : Tendsto (fun n => cubicRate (SideMap n) n) atTop (𝓝 sIc) := by
    simpa [WordRates.height] using cubic_limit []
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 2/2)
  rw [mul_zero] at he
  have hh := hex_limit.add he
  rw [add_zero] at hh
  apply le_of_tendsto_of_tendsto hc hh
  filter_upwards with n
  simp only [div_mul_div_comm, mul_one]
  exact finite_le _ _

/-- Uniform comparison of the two cut faces for *any* bounded test,
including one chosen differently on every transverse torus. -/
theorem window (h : sIh ≤ sIc) (v : List Bool) {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ F : Layers.Mask (Side n) → ℝ,
      (∀ x y, (∀ p ∈ rect (n+1) (n+1) l m, x p = y p) → F x = F y) →
      (∀ x, |F x| ≤ C) →
      |disparity v n (rect (n+1) (n+1) l m) F| ≤ ε := by
  filter_upwards [tests v (Nat.mul_pos hl hm) h he hC (cubic_limit v) hex_limit] with n hn
  exact hn _ (connected _ _ hl hm) (card_le _ _ _ _)

def Contrast : Prop :=
  ∃ (v : List Bool) (l m : ℕ) (C ε : ℝ), 0 < l ∧ 0 < m ∧ 0 < C ∧ 0 < ε ∧
    ∃ᶠ n in atTop, ∃ F : Layers.Mask (Side n) → ℝ,
      (∀ x y, (∀ p ∈ rect (n+1) (n+1) l m, x p = y p) → F x = F y) ∧
      (∀ x, |F x| ≤ C) ∧ ε < |disparity v n (rect (n+1) (n+1) l m) F|

theorem strict_of_contrast (h : Contrast) : sIc < sIh := by
  obtain ⟨v,l,m,C,ε,hl,hm,hC,he,hf⟩ := h
  by_contra! hn
  obtain ⟨n,⟨F,hF,hb,hd⟩,hw⟩ := (hf.and_eventually (window hn v hl hm hC he)).exists
  exact hd.not_ge (hw F hF hb)

end
end IceEntropy.BulkRigidity
