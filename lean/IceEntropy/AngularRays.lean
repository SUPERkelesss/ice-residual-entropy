module

public import IceEntropy.AngularRigidity
import all IceEntropy.AngularRigidity
public import IceEntropy.CornerDrop

/-! From compact angular charts to the unbounded corner in PC §5.
The local construction of the charts remains an analytic hypothesis. -/

@[expose] public section
namespace IceEntropy.AngularRays
open AngularRigidity Set

def Angular (h : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ (f : Chart) (L : ℝ → ℝ → ℝ),
    (∀ s ∈ Icc u v, h s = s * f.p s - f.q s) ∧
    (∀ s ∈ Icc u v, f.E s = L (f.p s) (f.q s)) ∧
    Basic f u v ∧ Supports f L u v ∧
    ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, f.p a ≠ f.p b →
      (f.q a ≠ f.q b ∨ 0 ∈ Icc u v) →
      L ((f.p a + f.p b)/2) ((f.q a + f.q b)/2) < (f.E a + f.E b)/2

variable {h : ℝ → ℝ}

theorem affine {u v : ℝ} (huv : u ≤ v) (ha : Angular h u v) :
    ∃ p q : ℝ, ∀ s ∈ Icc u v, h s = s*p - q := by
  obtain ⟨f,L,rep,cost,basic,support,strict⟩ := ha
  have reg : Regular f u v := by
    apply chain_rule basic
    intro s hs t ht
    have hh := support s hs t ht t ht
    rw [show (f.p t + f.p t)/2 = f.p t by ring,
      show (f.q t + f.q t)/2 = f.q t by ring, ← cost t ht] at hh
    unfold gap
    linarith only [hh]
  refine ⟨f.p u, f.q u, fun s hs => ?_⟩
  obtain ⟨hp,hq⟩ := rigid reg support strict s hs u ⟨le_rfl,huv⟩
  rw [rep s hs, hp, hq]

def Slopes (h : ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → 0 ≤ h y - h x ∧ h y - h x ≤ (y-x)/2

def Bounds (h : ℝ → ℝ) : Prop :=
  ∀ x, min (x/2) 0 - 1 ≤ h x ∧ h x ≤ min (x/2) 0

theorem continuous_height (hs : Slopes h) : Continuous h := by
  refine Metric.continuous_iff.mpr fun x ε he => ⟨ε,he,fun y hy => ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  rcases le_total x y with hxy|hyx
  · constructor <;> linarith [(hs x y hxy).1, (hs x y hxy).2]
  · constructor <;> linarith [(hs y x hyx).1, (hs y x hyx).2]

theorem left_ray (hs : Slopes h) (hb : Bounds h)
    (hl : ∀ x z, 0 < x → x < z → -x/2 - h (-x) < 1 → Angular h (-z) (-x)) :
    CornerDrop.Ray (fun x => -x/2 - h (-x)) := by
  have hc := continuous_height hs
  constructor
  · exact (continuous_id.neg.div_const 2).sub (hc.comp continuous_id.neg)
  · intro x hx
    have h₁ := hb (-x)
    rw [min_eq_left (by linarith : -x/2 ≤ 0)] at h₁
    exact ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  · intro x y _ hxy
    linarith [(hs (-y) (-x) (neg_le_neg hxy)).2]
  · intro x y z hx hxy hyz hd
    rcases (hxy.trans hyz).eq_or_lt with rfl|hxz
    · ring
    obtain ⟨p,q,f⟩ := affine (neg_le_neg hxz.le) (hl x z hx hxz hd)
    rw [f (-x) ⟨neg_le_neg hxz.le,le_rfl⟩, f (-y) ⟨neg_le_neg hyz,neg_le_neg hxy⟩,
      f (-z) ⟨le_rfl,neg_le_neg hxz.le⟩]
    ring

theorem right_ray (hs : Slopes h) (hb : Bounds h)
    (hr : ∀ x z, 0 < x → x < z → -h x < 1 → Angular h x z) :
    CornerDrop.Ray (fun x => -h x) := by
  constructor
  · exact (continuous_height hs).neg
  · intro x hx
    have h₁ := hb x
    rw [min_eq_right (by linarith : 0 ≤ x/2)] at h₁
    exact ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  · intro x y _ hxy
    linarith [(hs x y hxy).1]
  · intro x y z hx hxy hyz hd
    rcases (hxy.trans hyz).eq_or_lt with rfl|hxz
    · ring
    obtain ⟨p,q,f⟩ := affine hxz.le (hr x z hx hxz hd)
    rw [f x ⟨le_rfl,hxz.le⟩, f y ⟨hxy,hyz⟩, f z ⟨hxz.le,le_rfl⟩]
    ring

theorem junction (hj : -h 0 < 1 → ∃ r : ℝ, 0 < r ∧ Angular h (-r) r) :
    -h 0 < 1 → ∃ r : ℝ, 0 < r ∧ h (-r) + h r = 2*h 0 := by
  intro hd
  obtain ⟨r,hr,ha⟩ := hj hd
  have hle : -r ≤ r := by linarith
  obtain ⟨p,q,f⟩ := affine hle ha
  refine ⟨r,hr,?_⟩
  rw [f (-r) ⟨le_rfl,hle⟩, f r ⟨hle,le_rfl⟩, f 0 ⟨by linarith,hr.le⟩]
  ring

theorem full_drop (hs : Slopes h) (hb : Bounds h)
    (hl : ∀ x z, 0 < x → x < z → -x/2 - h (-x) < 1 → Angular h (-z) (-x))
    (hr : ∀ x z, 0 < x → x < z → -h x < 1 → Angular h x z)
    (hj : -h 0 < 1 → ∃ r : ℝ, 0 < r ∧ Angular h (-r) r) :
    ∀ x, h x = min (x/2) 0 - 1 :=
  CornerDrop.full_drop h (left_ray hs hb hl) (right_ray hs hb hr) (junction hj)

end IceEntropy.AngularRays
