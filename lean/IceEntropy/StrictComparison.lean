module

public import IceEntropy.HomogeneousChart
public import IceEntropy.LogEnvelope
public import IceEntropy.LogInner

/-! A finite combination of four planes produces all the compact strict
competitors for the two angular problems. No covering or averaging is
needed, including on an interval meeting the vertical axis. -/

@[expose] public section
namespace IceEntropy.StrictComparison
open Set MeasureTheory Real SlabIntegral LogGeometry AngularDomination
open LogEnvelope LogInner LogRamp LogWalls LogReserve HomogeneousChart
noncomputable section

variable {a b t k u v : ℝ} {h : ℝ → ℝ}

theorem safe_plane {p q : ℝ} (hp : |p| ≤ a) (hq : |q| ≤ b) (c : ℝ) :
    Safe a b (plane p q c) :=
  ⟨plane_lip _ _ _,fun _ => (p,q),measurable_const,plane_gradient _ _ _,fun _ => ⟨hp,hq⟩⟩

theorem safe_barrier (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ a)
    (hk : 0 < k) (hk' : k < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c M, Safe (a-δ) (b-δ) (barrier t b k c δ M) := by
  let δ := min (min (a/2) (b/2)) (min (a-k*a) (b-k*b))
  have hd : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (sub_pos.mpr (mul_lt_of_lt_one_left ha hk'))
      (sub_pos.mpr (mul_lt_of_lt_one_left hb hk')))
  obtain ⟨⟨da,db⟩,⟨ka,kb⟩⟩ := And.intro
    (le_min_iff.mp (show δ ≤ min (a/2) (b/2) from min_le_left _ _))
    (le_min_iff.mp (show δ ≤ min (a-k*a) (b-k*b) from min_le_right _ _))
  have ep : |k*t| ≤ a-δ := by
    rw [abs_mul,abs_of_pos hk]
    linarith [mul_le_mul_of_nonneg_left ht hk.le]
  have eq : |k*b| ≤ b-δ := by rw [abs_of_pos (mul_pos hk hb)]; linarith
  have zp : |(0:ℝ)| ≤ a-δ := by rw [abs_zero]; linarith
  have dp : |δ| ≤ a-δ := by rw [abs_of_pos hd]; linarith
  have dn : |-δ| ≤ a-δ := by rw [abs_neg]; exact dp
  have dq : |-δ| ≤ b-δ := by rw [abs_neg,abs_of_pos hd]; linarith
  refine ⟨δ,hd,fun c M => ?_⟩
  unfold barrier
  rw [inner_planes _ _ _ _ hk,wall_planes _ _ hd]
  exact ((safe_plane ep eq c).min (safe_plane zp eq c)).max
    ((safe_plane dp dq (-M)).max (safe_plane dn dq (-M)))

theorem reserve (huv : u < v) (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ a)
    (hl : LipschitzWith ⟨a,ha.le⟩ h) (hf : ∀ᵐ s : ℝ, |flux h s| ≤ b)
    (hn : ∀ s, h s ≤ 0) (hu : ∀ s, h s ≤ edge t s + b)
    (gap : ∀ s ∈ Icc u v, edge t s - b < h s) : Reserve u v a b h := by
  obtain ⟨k,c,hk,hk',hc,low⟩ := contract huv hb hl.continuous gap
  obtain ⟨δ,hd,safe⟩ := safe_barrier ha hb ht hk hk'
  obtain ⟨M,hm,hw⟩ := below hl.continuous u v hd
  obtain ⟨R,hr,hi,ho⟩ := outside hb hk' hc hd hm hn hu u v
  obtain ⟨md,bd,_⟩ := AngularTrace.derivative hl
  have mq : Measurable (flux h) := (measurable_id.mul md).sub hl.continuous.measurable
  have hq : ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ rect a b := hf.mono fun s hs => ⟨bd s,hs⟩
  have hp : ∀ᵐ x ∂μ, base (deriv h) (flux h) x ∈ rect a b :=
    Measure.quasiMeasurePreserving_fst.ae hq
  refine ⟨R,δ,comparison (lift_lip hl) (lift_gradient hl) md mq hp (safe c M) hd hr hi ?_ ho⟩
  intro x hx
  exact max_lt (low x hx) (hw x hx.1 (by simpa only [mem_Icc,zero_add] using hx.2))

theorem flux_neg (h : ℝ → ℝ) (s : ℝ) : flux (-h) s = -flux h s := by
  simp only [flux,deriv.neg,Pi.neg_apply]
  ring

theorem flip (hr : Reserve u v a b (-h)) : Reserve u v a b h := by
  obtain ⟨R,δ,z,hs⟩ := hr
  refine ⟨R,δ,-z,hs.size,hs.horizontal,hs.pos,compactTests.neg_mem hs.test,?_⟩
  filter_upwards [hs.field] with x hx
  have eq : base (deriv (-h)) (flux (-h)) x + z x =
      -(base (deriv h) (flux h) x + (-z) x) := by
    ext <;> simp [base,deriv.neg,flux_neg,add_comm]
  rw [eq] at hx
  have negmem (p : P) : -p ∈ rect a b ↔ p ∈ rect a b := by
    simp [rect]
  refine ⟨(negmem _).mp hx.1,fun ho => by simp [hx.2.1 ho],?_⟩
  intro hi e he
  have hh := hx.2.2 hi (-e) (by simpa using he)
  rwa [← neg_add,negmem] at hh

end
end IceEntropy.StrictComparison
