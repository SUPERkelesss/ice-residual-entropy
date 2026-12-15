module

public import IceEntropy.LogRamp
public import IceEntropy.LogWalls
public import IceEntropy.LogReserve

/-!
One piecewise affine function supplies a strict comparison on the entire
interval. Its inner part is the contracted trace at the limiting vertical
speed, raised by c. Its outer part forces the change into a compact set.
-/

@[expose] public section
namespace IceEntropy.LogInner
open Set LogGeometry LogWalls LogRamp LogReserve Real
noncomputable section

def edge (t s : ℝ) := min (t*s) 0

def inner (t b k c : ℝ) (x : P) := c + exp x.2 * (k*(edge t x.1 - b))

def barrier (t b k c δ M : ℝ) (x : P) := max (inner t b k c x) (wall δ M x)

variable {t a b u v k c δ M : ℝ} {h : ℝ → ℝ}

theorem contract (huv : u < v) (hb : 0 < b) (ch : Continuous h)
    (gap : ∀ s ∈ Icc u v, edge t s - b < h s) :
    ∃ k c : ℝ, 0 < k ∧ k < 1 ∧ 0 < c ∧
      ∀ x : P, band u v 0 x → inner t b k c x < lift h x := by
  have neg (s : ℝ) : edge t s - b < 0 :=
    sub_neg.mpr ((min_le_right _ _).trans_lt hb)
  let r := fun s => h s / (edge t s - b)
  have ct : Continuous (edge t) := by unfold edge; fun_prop
  have cr : Continuous r := ch.div (ct.sub continuous_const) (fun s => (neg s).ne)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv.le) cr.continuousOn
  have hr : r s < 1 := (div_lt_iff_of_neg (neg s)).mpr (by simpa using gap s hs)
  obtain ⟨k,hk,hk'⟩ := exists_between (max_lt hr zero_lt_one)
  have hgap (w) (hw : w ∈ Icc u v) : k*(edge t w - b) < h w :=
    (div_lt_iff_of_neg (neg w)).mp ((hm hw).trans_lt ((le_max_left _ _).trans_lt hk))
  let g := fun w => h w - k*(edge t w - b)
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨w,hw,hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) cg.continuousOn
  obtain ⟨c,hc,hl⟩ := exists_between (show 0 < g w from sub_pos.mpr (hgap w hw))
  refine ⟨k,c,(le_max_right _ _).trans_lt hk,hk',hc,?_⟩
  intro x hx
  have he := (hl.trans_le (hmin hx.1)).trans_le
    (le_mul_of_one_le_left (sub_nonneg.mpr (hgap x.1 hx.1).le) (one_le_exp hx.2.1))
  unfold g at he
  unfold inner lift
  linarith

theorem outside (hb : 0 < b) (hk : k < 1) (hc : 0 < c) (hd : 0 < δ) (hm : 0 < M)
    (hn : ∀ s, h s ≤ 0) (hu : ∀ s, h s ≤ edge t s + b) (u v : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ Icc u v ⊆ Icc (-R) R ∧
      ∀ x : P, x ∉ box R 0 → lift h x ≤ barrier t b k c δ M x := by
  obtain ⟨S,hs,bd⟩ := bounded hd hm (show 0 < c/(2*b) by positivity)
  let R := max S (max (-u) v)
  have hsr : S ≤ R := le_max_left _ _
  obtain ⟨hl,hr⟩ := max_le_iff.mp (show max (-u) v ≤ R from le_max_right _ _)
  refine ⟨R,hs.trans hsr,fun s h => ⟨(neg_le.mp hl).trans h.1,h.2.trans hr⟩,?_⟩
  intro x hx
  by_contra! hlt
  obtain ⟨hi,hw⟩ := max_lt_iff.mp hlt
  have hw' : wall δ M x ≤ 0 := hw.le.trans (mul_nonpos_of_nonneg_of_nonpos
    (exp_pos _).le (hn _))
  have hp : c/(2*b) ≤ exp x.2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*b)]
    have e : k * (edge t x.1 - b) ≥ edge t x.1 - b :=
      le_mul_of_le_one_left (sub_nonpos.mpr ((min_le_right _ _).trans hb.le)) hk.le
    unfold inner lift at hi
    linarith only [hi,mul_le_mul_of_nonneg_left e (exp_pos x.2).le,
      mul_le_mul_of_nonneg_left (hu x.1) (exp_pos x.2).le]
  obtain ⟨h₁,h₂⟩ := bd x hp hw'
  exact hx ⟨⟨(neg_le_neg hsr).trans h₁.1,h₁.2.trans hsr⟩,
    by simpa only [zero_sub,zero_add] using
      (show x.2 ∈ Icc (-R) R from ⟨(neg_le_neg hsr).trans h₂.1,h₂.2.trans hsr⟩)⟩

theorem inner_planes (t b k c : ℝ) (hk : 0 < k) :
    inner t b k c = fun x => min (plane (k*t) (k*b) c x) (plane 0 (k*b) c x) := by
  funext x
  simp only [inner,edge,plane,zero_mul,← add_min,← mul_min_of_nonneg _ _ (exp_pos x.2).le,
    min_sub_sub_right]
  rw [mul_sub,mul_min_of_nonneg _ _ hk.le,mul_zero,← mul_assoc]

theorem wall_planes (δ M : ℝ) (hd : 0 < δ) :
    wall δ M = fun x => max (plane δ (-δ) (-M) x) (plane (-δ) (-δ) (-M) x) := by
  funext x
  simp only [wall,plane,sub_neg_eq_add,neg_mul]
  rw [← add_max,← mul_max_of_nonneg _ _ (exp_pos x.2).le,max_add_add_right,← abs_eq_max_neg,
    abs_mul,abs_of_pos hd]

end
end IceEntropy.LogInner
