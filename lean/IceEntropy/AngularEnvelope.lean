module

public import IceEntropy.PlaneCorners
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact

/-!
The one-dimensional envelope comparison and integral contradiction of
plane-corners-alternate.md, section 4. The existence of a homogeneous blow-up and
its bounded angular subgradients remains a written proof.
-/

public section
namespace IceEntropy.AngularEnvelope
open IceEntropy.PlaneCorners MeasureTheory Set Filter Topology
noncomputable section

/-- The locally absolutely continuous primitive used on the angular line. -/
structure Primitive (K G : ℝ → ℝ) : Prop where
  cont : Continuous K
  integrable : ∀ x y : ℝ, IntervalIntegrable G volume x y
  integral : ∀ x y : ℝ, K y - K x = ∫ t in x..y, G t

private theorem avoid (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
  rw [ae_iff]
  simp

/-- Above the proposed barrier, a derivative no larger than the current
ratio prevents any first positive excursion of that ratio. -/
theorem barrier {K G : ℝ → ℝ} (h : Primitive K G)
    (a b c m : ℝ) (hab : a ≤ b) (hc : 0 < a+c) (hi : K a ≤ m*(a+c))
    (step : ∀ᵐ x : ℝ, a < x → x < b → m*(x+c) < K x →
                         G x * (x+c) ≤ K x) :
    K b ≤ m*(b+c) := by
  let r := fun x => K x / (x+c)
  have pos (x : ℝ) (hx : x ∈ Icc a b) : 0 < x+c := by linarith [hx.1]
  have hr : ContinuousOn r (Icc a b) :=
    h.cont.continuousOn.div (continuous_id.add continuous_const).continuousOn
      (fun x hx => (pos x hx).ne')
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hr
  have top (x : ℝ) (hx : x ∈ Icc a b) : K x ≤ r y * (x+c) :=
    (div_le_iff₀ (pos x hx)).mp (hmax hx)
  by_cases hy' : r y ≤ m
  · exact (top b ⟨hab,le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right hy' (pos b ⟨hab,le_rfl⟩).le)
  have hset : IsClosed {x | K x ≤ m*(x+c)} :=
    isClosed_le h.cont (continuous_const.mul (continuous_id.add continuous_const))
  obtain ⟨z,hz⟩ := ((isCompact_Icc : IsCompact (Icc a y)).inter_right hset).exists_isGreatest
    ⟨a, ⟨le_rfl, hy.1⟩, hi⟩
  have hz₁ : a ≤ z := hz.1.1.1
  have hz₂ : z ≤ y := hz.1.1.2
  have hz₃ : K z ≤ m*(z+c) := hz.1.2
  have hb : G ≤ᵐ[volume.restrict (Icc z y)] (fun _ => r y) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [step,avoid z,avoid y] with x hx hxz hxy
    rintro ⟨hl,hu⟩
    have ax : a < x := hz₁.trans_lt (lt_of_le_of_ne hl (Ne.symm hxz))
    have xb : x < b := (lt_of_le_of_ne hu hxy).trans_le hy.2
    have vio : m*(x+c) < K x := by
      by_contra! hv
      exact hxz (le_antisymm (hz.2 (show x ∈ Icc a y ∩ {t | K t ≤ m*(t+c)} from
        ⟨⟨ax.le,hu⟩,hv⟩)) hl)
    apply le_of_mul_le_mul_right _ (pos x ⟨ax.le, xb.le⟩)
    exact (hx ax xb vio).trans (top x ⟨ax.le,xb.le⟩)
  have hint := intervalIntegral.integral_mono_ae_restrict hz₂ (h.integrable z y)
    intervalIntegrable_const hb
  rw [← h.integral, intervalIntegral.integral_const, smul_eq_mul] at hint
  have heq : K y = r y * (y+c) := (div_mul_cancel₀ (K y) (pos y hy).ne').symm
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hy') (show 0 < z+c by linarith)
  nlinarith

/-- All the directional data used at a regular angle. In the first
alternative the two components of the primal gradient are zero. -/
def AngularData (s p q k g : ℝ) : Prop :=
  (p = 0 ∧ q = 0 ∧ ∃ a₁ a₂ : ℝ, k = (a₁+a₂)/2 + s*g ∧
    |a₁+g/3| ≤ κ ∧ |a₂-g/3| ≤ κ ∧ |a₁/3+g| ≤ κ) ∨
  (0 < p ∧ q ≤ s*p ∧ ∃ w₁ w₂ a₁ a₂ : ℝ, k = (a₁+a₂)/2 + s*g ∧
    w₁-w₂ = 2*q ∧ 0 ≤ (a₁+a₂)/2 ∧
    SupportOrder p w₁ a₁ g ∧ SupportOrder p w₂ a₂ (-g))

/-- A constant bound or the differential inequality suffices in each range. -/
def Control (s k g c m : ℝ) : Prop :=
  (k ≤ m*(s+c) ∧ g ≤ 12*κ/5) ∨ g*(s+c) ≤ k

theorem bands {s p q k g : ℝ} (hs : 0 < s) (h : AngularData s p q k g) :
    (s < 1/3 → Control s k g 1 κ) ∧
    (1/3 < s → s < 1 → Control s k g (1/2) (8*κ/5)) ∧
    (1 < s → Control s k g 0 (12*κ/5)) := by
  rcases h with ⟨_,_,a₁,a₂,rfl,ha,hb,hc⟩ | ⟨hp,hq,w₁,w₂,a₁,a₂,rfl,hw,ha,hb,hc⟩
  · obtain ⟨hg,h₁,h₂⟩ := origin a₁ a₂ g ha hb hc
    have hg' := (abs_le.mp hg).2
    have gu : g ≤ 12*κ/5 := by simp only [kappa_eq] at *; linarith
    have small := origin_small _ _ _ h₁ h₂ hs.le
    refine ⟨fun h₃ => Or.inl ⟨?_,gu⟩, fun h₃ h₄ => Or.inl ⟨?_,gu⟩,
        fun h₄ => Or.inl ⟨?_,gu⟩⟩
    · have h₅ := small (by linarith)
      simp only [kappa_eq] at *
      linarith
    · have h₅ := small (by linarith)
      simp only [kappa_eq] at *
      linarith
    · by_cases h₅ : s ≤ 4/3
      · have h₆ := small h₅
        simp only [kappa_eq] at *
        linarith
      · have h₆ := origin_large _ _ _ h₂ hg' (le_of_not_ge h₅)
        simp only [kappa_eq] at *
        linarith
  · refine ⟨fun h₃ => Or.inr ?_, fun _ h₄ => Or.inr ?_, fun _ => Or.inr ?_⟩
    · by_cases hg : 0 < g
      · have h₅ := third _ _ _ _ _ _ _ hp
          (show q < p/3 by nlinarith) hg hw hb hc
        nlinarith
      · nlinarith
    · by_cases hg : 0 < g
      · have h₅ := whole _ _ _ _ _ _ _ hp
          (show q < p by nlinarith) hg hw hb hc
        nlinarith
      · nlinarith
    · nlinarith

theorem envelope {K G p q : ℝ → ℝ} (h : Primitive K G) (h0 : K 0 ≤ κ)
    (hd : ∀ᵐ s : ℝ, 0 < s → AngularData s (p s) (q s) (K s) (G s)) :
    (∀ x, 0 ≤ x → x ≤ 1/3 → K x ≤ κ*(x+1)) ∧
    (∀ x, 1/3 ≤ x → x ≤ 1 → K x ≤ 8*κ/5*(x+1/2)) ∧
    (∀ x, 1 ≤ x → K x ≤ 12*κ/5*x) ∧
    (∀ᵐ x : ℝ, 0 < x → G x ≤ 12*κ/5) := by
  have h₁ : ∀ x, 0 ≤ x → x ≤ 1/3 → K x ≤ κ*(x+1) := by
    intro x hx hx'
    refine barrier h _ _ _ _ hx (by norm_num) (by simpa using h0) ?_
    filter_upwards [hd] with s hs
    intro ha hb hv
    exact ((bands ha (hs ha)).1 (hb.trans_le hx')).resolve_left fun h' =>
      (not_le_of_gt hv) h'.1
  have h₂ : ∀ x, 1/3 ≤ x → x ≤ 1 → K x ≤ 8*κ/5*(x+1/2) := by
    intro x hx hx'
    refine barrier h _ _ _ _ hx (by norm_num) ?_ ?_
    · linarith [h₁ (1/3) (by norm_num) le_rfl]
    filter_upwards [hd] with s hs
    intro ha hb hv
    have pos : 0 < s := by linarith
    exact ((bands pos (hs pos)).2.1 ha (hb.trans_le hx')).resolve_left fun h' =>
      (not_le_of_gt hv) h'.1
  have h₃ : ∀ x, 1 ≤ x → K x ≤ 12*κ/5*x := by
    intro x hx
    have hb : K x ≤ 12*κ/5*(x+0) := by
      refine barrier h _ _ _ _ hx (by norm_num) ?_ ?_
      · linarith [h₂ 1 (by norm_num) le_rfl]
      filter_upwards [hd] with s hs
      intro ha _ hv
      have pos : 0 < s := by linarith
      exact ((bands pos (hs pos)).2.2 ha).resolve_left fun h' =>
        (not_le_of_gt hv) h'.1
    simpa using hb
  refine ⟨h₁,h₂,h₃,?_⟩
  filter_upwards [hd, avoid (1/3), avoid 1] with x hx hn hn'
  intro hpos
  have steps := bands hpos (hx hpos)
  rcases lt_or_gt_of_ne hn with hl | hl
  · rcases steps.1 hl with h' | h'
    · exact h'.2
    · have bound : G x ≤ κ := le_of_mul_le_mul_right
        (h'.trans (h₁ x hpos.le hl.le)) (by linarith)
      simp only [kappa_eq] at *
      linarith
  rcases lt_or_gt_of_ne hn' with hu | hu
  · rcases steps.2.1 hl hu with h' | h'
    · exact h'.2
    · have bound : G x ≤ 8*κ/5 := le_of_mul_le_mul_right
        (h'.trans (h₂ x hl.le hu.le)) (by linarith)
      simp only [kappa_eq] at *
      linarith
  · rcases steps.2.2 hu with h' | h'
    · exact h'.2
    · rw [add_zero] at h'
      exact le_of_mul_le_mul_right (h'.trans (h₃ x hu.le)) hpos

/-- Given an a.e. regularity predicate and an integrable nonnegative
deficit, find regular angles with angle times deficit tending to zero. -/
theorem good_angles {W d : ℝ → ℝ} (hw : Primitive d W)
    {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    {P : ℝ → Prop} (hp : ∀ᵐ x : ℝ, 0 < x → 0 ≤ W x ∧ P x) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ (∀ n, 1 ≤ s n ∧ 0 ≤ W (s n) ∧ P (s n)) ∧
      Tendsto (fun n => s n * W (s n)) atTop (𝓝 0) := by
  have aux (T e : ℝ) (hT : 0 < T) (he : 0 < e) :
      ∃ x ∈ Icc T (2*T), (0 ≤ W x ∧ P x) ∧ x*W x ≤ 2*(d (2*T) - d T + e) := by
    by_contra! no
    let a := (d (2*T) - d T + e) / T
    have lb : (fun _ => a) ≤ᵐ[volume.restrict (Icc T (2*T))] W := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hp] with x hx
      intro h
      have ok := hx (hT.trans_le h.1)
      have bad := no x h ok
      apply (div_le_iff₀ hT).mpr
      nlinarith [mul_le_mul_of_nonneg_right h.2 ok.1]
    have hi := intervalIntegral.integral_mono_ae_restrict (by linarith : T ≤ 2*T)
      intervalIntegrable_const (hw.integrable T (2*T)) lb
    rw [← hw.integral, intervalIntegral.integral_const, smul_eq_mul,
      show 2*T-T = T by ring, mul_comm T a, div_mul_cancel₀ _ hT.ne'] at hi
    linarith
  let T := fun n : ℕ => (n:ℝ)+1
  have ht (n) : 1 ≤ T n := by unfold T; simp
  have pt (n) : 0 < T n := by linarith [ht n]
  have hex (n : ℕ) := aux (T n) (1/T n) (pt n) (one_div_pos.mpr (pt n))
  choose s h₁ h₂ h₃ using hex
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n => 2*T n) atTop atTop := tendsto_atTop_mono
    (fun n => by linarith [pt n]) hT
  refine ⟨s,tendsto_atTop_mono (fun n => (h₁ n).1) hT,
    fun n => ⟨(ht n).trans (h₁ n).1,h₂ n⟩,
    squeeze_zero (fun n => mul_nonneg ((pt n).le.trans (h₁ n).1) (h₂ n).1) h₃ ?_⟩
  have he : Tendsto (fun n => 1/T n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [Function.comp_def] using
    ((((hd.comp h2).sub (hd.comp hT)).add he).const_mul 2)

/-- No density continuous on the gradient square, with the saturated
lower bound of (6), can satisfy the conditions forced by a tent.
The inputs include the angular identity (12), the absolute continuity
statements and the a.e. dual inequalities from the variational argument. -/
theorem impossible {K G W d q : ℝ → ℝ} (h : Primitive K G)
    (h0 : K 0 ≤ κ) (hW : Primitive d W) (hd0 : d 0 = 0)
    {D : ℝ} (hD : D ∈ Icc (-(1/2:ℝ)) (1/2)) (hd : Tendsto d atTop (𝓝 D))
    (hprod : ∀ x : ℝ, IntervalIntegrable (fun t => W t * G t) volume 0 x)
    (c : ℝ) (hlb : ∀ᵐ s : ℝ, 0 < s → -c ≤ G s)
    (M : ℝ × ℝ → ℝ)
    (hM : ContinuousOn M (Icc (-(1/2)) (1/2) ×ˢ Icc (-(1/2)) (1/2)))
    (sat : 477/1000 + 8/9*D^2 < M (1/2,D))
    (data : ∀ᵐ s : ℝ, 0 < s → AngularData s (1/2-W s) (q s) (K s) (G s))
    (identity : ∀ᵐ s : ℝ, 0 < s → 0 ≤ W s ∧
       (1/2-W s, q s) ∈ Icc (-(1/2:ℝ)) (1/2) ×ˢ Icc (-(1/2:ℝ)) (1/2) ∧
       q s = d s-s*W s ∧
       M (1/2-W s, q s) = K 0/2 + (∫ t in (0:ℝ)..s, W t*G t) - W s*K s) :
    False := by
  have gu := (envelope h h0 data).2.2.2
  have low (x : ℝ) (hx : 0 ≤ x) : K 0-c*x ≤ K x := by
    have le : (fun _ => -c) ≤ᵐ[volume.restrict (Icc 0 x)] G := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hlb,avoid 0] with s hs hn
      intro h'
      exact hs (lt_of_le_of_ne h'.1 (Ne.symm hn))
    have hi := intervalIntegral.integral_mono_ae_restrict hx intervalIntegrable_const
      (h.integrable 0 x) le
    rw [← h.integral, intervalIntegral.integral_const, smul_eq_mul] at hi
    linarith
  have upper (x : ℝ) (hx : 0 ≤ x) :
      (∫ t in (0:ℝ)..x, W t*G t) ≤ 12*κ/5*d x := by
    have le : (fun t => W t * G t) ≤ᵐ[volume.restrict (Icc 0 x)]
        (fun t => 12*κ/5 * W t) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [gu,identity,avoid 0] with s hs hi hn
      intro h'
      have pos := lt_of_le_of_ne h'.1 (Ne.symm hn)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hs pos) (hi pos).1
    have hi := intervalIntegral.integral_mono_ae_restrict hx (hprod x)
      ((hW.integrable 0 x).const_mul _) le
    rwa [intervalIntegral.integral_const_mul, ← hW.integral, hd0, sub_zero] at hi
  obtain ⟨s,hs,ok,hsmall⟩ := good_angles hW hd identity
  have hw : Tendsto (fun n => W (s n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (ok n).2.1)
      (fun n => le_mul_of_one_le_left (ok n).2.1 (ok n).1) hsmall
  have hp : Tendsto (fun n => 1/2 - W (s n)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub hw
  have hq : Tendsto (fun n => q (s n)) atTop (𝓝 D) := by
    have he : (fun n => q (s n)) = fun n => d (s n) - s n*W (s n) :=
      funext fun n => (ok n).2.2.2.1
    rw [he]
    simpa [Function.comp_def] using (hd.comp hs).sub hsmall
  have hlim : Tendsto (fun n => M (1/2-W (s n), q (s n))) atTop (𝓝 (M (1/2,D))) :=
    (hM (1/2,D) ⟨⟨by norm_num,le_rfl⟩,hD⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hp.prodMk_nhds hq, Eventually.of_forall fun n => (ok n).2.2.1⟩)
  have hu : Tendsto
      (fun n => κ/2 + 12*κ/5*d (s n) - W (s n)*K 0 + c*(s n*W (s n)))
      atTop (𝓝 (κ/2+12*κ/5*D)) := by
    simpa [Function.comp_def] using (((tendsto_const_nhds (x := κ/2)).add
      ((hd.comp hs).const_mul (12*κ/5))).sub (hw.mul_const (K 0))).add (hsmall.const_mul c)
  apply no_tent D _ sat
  refine le_of_tendsto_of_tendsto hlim hu (Eventually.of_forall ?_)
  intro n
  have hpos : 0 ≤ s n := zero_le_one.trans (ok n).1
  dsimp only
  rw [(ok n).2.2.2.2]
  nlinarith only [h0, upper (s n) hpos,
    mul_le_mul_of_nonneg_left (low (s n) hpos) (ok n).2.1]

end
end IceEntropy.AngularEnvelope
