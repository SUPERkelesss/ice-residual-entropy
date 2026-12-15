module

public import IceEntropy.StrictEntropy

/-!
# The entropy gap in terms of legal orientations

Equal heights in repeat units would give twice as many molecules for Ih.
Compare h hexagonal repeats with 2h cubic repeats, both with 4abh sites.
-/

@[expose] public section
namespace IceEntropy.CountGap
open Filter Topology PhysicalBoxes ClosedIce BoxRates ThermodynamicLimit
noncomputable section

theorem equal_size (a b h : ℕ) [NeZero a] [NeZero b] :
    Fintype.card (Bool × Site Unit a b (2*h)) = 4*a*b*h ∧
    Fintype.card (Bool × Site Bool a b h) = 4*a*b*h := by
  rw [MolecularConstant.vertices,MolecularConstant.vertices,Fintype.card_unit,Fintype.card_bool]
  exact ⟨by ring,rfl⟩

theorem log_ratio (a b h : ℕ) [NeZero a] [NeZero b] :
    Real.log (((network (graph ih a b h)).count : ℝ) /
      (network (graph ic a b (2*h))).count) / (4*(a:ℝ)*b*h) =
      rate ih a b h - rate ic a b (2*h) := by
  have p (e : ℕ) (he : 0 < e) : (e:ℝ) ≠ 0 := (Nat.cast_pos.mpr he).ne'
  rw [Real.log_div (p _ (TorusCount.count_pos _)) (p _ (TorusCount.count_pos _)),
    rate_eq,rate_eq,Fintype.card_bool,Fintype.card_unit,sub_div]
  push_cast
  ring

/-- In particular, there is no restriction on the aspect ratios. -/
theorem limit (A B H : ℕ → ℕ) [∀ n, NeZero (A n)] [∀ n, NeZero (B n)]
    (x : Tendsto A atTop atTop) (y : Tendsto B atTop atTop) (z : Tendsto H atTop atTop) :
    Tendsto (fun n => Real.log (((network (graph ih (A n) (B n) (H n))).count : ℝ) /
      (network (graph ic (A n) (B n) (2*H n))).count) / (4*(A n:ℝ)*B n*H n))
      atTop (𝓝 (sIh-sIc)) := by
  have t : Tendsto (fun n => 2*H n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (H n) (by decide : 0 < 2)) z
  exact (((valid ih).2 A B H x y z).sub ((valid ic).2 A B _ x y t)).congr'
    (.of_forall fun n => (log_ratio _ _ _).symm)

/-- Uniform exponential separation for all sufficiently large boxes.
The positive constant and the minimum side length are existential. -/
theorem exponential :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m : ℕ, 0 < m ∧
      ∀ (a b h : ℕ) [NeZero a] [NeZero b], m ≤ a → m ≤ b → m ≤ h →
        Real.exp (ε*(4*(a:ℝ)*b*h)) * (network (graph ic a b (2*h))).count <
          ((network (graph ih a b h)).count : ℝ) := by
  have pos := sub_pos.mpr sIc_lt_sIh
  let C := 4*Real.log 2
  have c : 0 ≤ C := by unfold C; positivity
  have t : Tendsto (fun n => BoxLimit.error C n n n) atTop (𝓝 0) :=
    BoxLimit.error_zero C tendsto_id tendsto_id tendsto_id
  obtain ⟨m,hm,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (t.eventually (gt_mem_nhds (show 0 < (sIh-sIc)/4 by positivity)))).exists
  refine ⟨(sIh-sIc)/2,half_pos pos,m,hm,?_⟩
  intro a b h na nb u v w
  have k {j : ℕ} (l : m ≤ j) : 1/(j:ℝ) ≤ 1/(m:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr l)
  have bound {j : ℕ} (l : m ≤ j) : BoxLimit.error C a b j < (sIh-sIc)/4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (k u) (k v)) (k l)) c) e
  have ha := hm.trans_le u
  have hb := hm.trans_le v
  have hh := hm.trans_le w
  have w' := w.trans (Nat.le_mul_of_pos_left h (by decide : 0 < 2))
  have icc : 0 < ((network (graph ic a b (2*h))).count : ℝ) :=
    Nat.cast_pos.mpr (TorusCount.count_pos _)
  have ihc : 0 < ((network (graph ih a b h)).count : ℝ) :=
    Nat.cast_pos.mpr (TorusCount.count_pos _)
  rw [← lt_div_iff₀ icc,← Real.lt_log_iff_exp_lt (div_pos ihc icc),
    ← lt_div_iff₀ (by positivity : 0 < 4*(a:ℝ)*b*h),log_ratio]
  have lo := (abs_lt.mp (((valid ih).1 a b h ha hb hh).trans_lt
    (bound w))).1
  have hi := (abs_lt.mp (((valid ic).1 a b (2*h) ha hb
    (hm.trans_le w')).trans_lt (bound w'))).2
  change -((sIh-sIc)/4) < rate ih a b h - sIh at lo
  change rate ic a b (2*h) - sIc < (sIh-sIc)/4 at hi
  linarith only [lo,hi]

end
end IceEntropy.CountGap
