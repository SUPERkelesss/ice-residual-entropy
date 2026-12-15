module

public import IceEntropy.CornerBarrier
public import IceEntropy.SawtoothOrder

/-! PC §5.2. One scale works for every modified extension satisfying
the comparison assumptions. The four boundary estimates are proved
before applying comparison on the rectangle. -/

@[expose] public section
namespace IceEntropy.InsertedPlane
open CornerScaling CornerBarrier SawtoothOrder CornerDrop Set

def RectangleComparison (U : Height) (τ : ℝ) : Prop :=
  (∀ x, |x| ≤ 4*τ → U x 0 ≤ plane τ x 0) →
  (∀ x, |x| ≤ 4*τ → U x τ ≤ plane τ x τ) →
  (∀ t ∈ Icc 0 τ, U (-4*τ) t ≤ plane τ (-4*τ) t) →
  (∀ t ∈ Icc 0 τ, U (4*τ) t ≤ plane τ (4*τ) t) →
  ∀ x, |x| ≤ 4*τ → ∀ t ∈ Icc 0 τ, U x t ≤ plane τ x t

structure Modified (H U : Height) (τ : ℝ) : Prop where
  below : ∀ x, |x| ≤ 4*τ → ∀ t ∈ Icc 0 τ, U x t ≤ H x t
  trace : ∀ x, |x| ≤ 4*τ → U x 0 = min (H x 0) (plane τ x 0)
  compare : RectangleComparison U τ

variable {H U : Height} {τ : ℝ}

theorem rectangle (ht : 0 < τ) (hb : Barrier H τ)
    (hc : ∀ x, |x| ≤ 4*τ → H x 0 = min (x/2) 0)
    (hv : ∀ x, |x| ≤ 4*τ → ∀ t, 0 ≤ t → H x t ≤ H x 0) (hu : Modified H U τ) :
    ∀ x, |x| ≤ 4*τ → ∀ t ∈ Icc 0 τ, U x t ≤ plane τ x t := by
  have edge (x : ℝ) (hx : x = -4*τ ∨ x = 4*τ) (t : ℝ) (ht' : t ∈ Icc 0 τ) :
      U x t ≤ plane τ x t := by
    have h : |x| ≤ 4*τ := abs_le.mpr (by rcases hx with h|h <;> constructor <;> linarith)
    calc
      U x t ≤ H x t := hu.below x h t ht'
      _ ≤ H x 0 := hv x h t ht'.1
      _ = min (x/2) 0 := hc x h
      _ ≤ plane τ x t := sides ht.le hx ht'.2
  apply hu.compare
  · intro x hx
    rw [hu.trace x hx]
    exact min_le_right _ _
  · intro x hx
    exact (hu.below x hx τ ⟨ht.le,le_rfl⟩).trans (plane_bound ht hb x hx)
  · exact edge _ (.inl rfl)
  · exact edge _ (.inr rfl)

/-- The vertical upper bound is local. The reflected midpoints fix the two
ends of the concave part of the tooth, with no assumption at its trough. -/
def Midpoints (H : Height) (B : ℝ) : Prop :=
  ∀ t, 0 ≤ t → H (-B) t = -B/2 ∧ H (1/2-B) t = 0

theorem local_upper {B : ℝ} (hB : 0 < B) (hC : B < 1/2)
    (ht : ∀ x, H x 0 = bottom B x) (hs : Horizontal H) (hm : Midpoints H B)
    (x : ℝ) (hx : |x| < min B (1/2-B)) (t : ℝ) (hp : 0 ≤ t) : H x t ≤ H x 0 := by
  obtain ⟨a,b⟩ := lt_min_iff.mp hx
  rw [ht, local_formula hB hC hx]
  exact le_min
    (by linarith [(hs t hp (-B) x (abs_lt.mp a).1.le).2, (hm t hp).1])
    (by linarith [(hs t hp x (1/2-B) (abs_lt.mp b).2.le).1, (hm t hp).2])

theorem inserted_drop {B : ℝ} (hB : 0 < B) (hC : B < 1/2)
    (ht : ∀ x, H x 0 = bottom B x) (hs : Horizontal H)
    (hc : Comparison H)
    (hv : ∀ x t, 0 ≤ t → H x 0 - t ≤ H x t) (hm : Midpoints H B)
    (ha : Charts (profile H)) :
    ∃ τ : ℝ, 0 < τ ∧ 4*τ < min B (1/2-B) ∧
      ∀ U : Height, Modified H U τ →
        ∀ x, |x| ≤ τ/4 → ∀ t, 0 < t → t ≤ τ → 11/12 ≤ (U x 0 - U x t)/t := by
  have he : 0 < min B (1/2-B) / 4 :=
    div_pos (lt_min hB (sub_pos.mpr hC)) (by norm_num)
  obtain ⟨n,hτ,hsmall,hbar⟩ := small_barrier (decreasing hB hC ht hc)
    (local_corner hB hC ht fun x hx z hz =>
      ⟨hv x z hz, local_upper hB hC ht hs hm x hx z hz⟩) hs ha he
  let τ := 1 / (Nat.factorial n : ℝ)
  have hδ : 4*τ < min B (1/2-B) := by unfold τ; linarith
  have hcorner (x : ℝ) (hx : |x| ≤ 4*τ) : H x 0 = min (x/2) 0 :=
    (ht x).trans (local_formula hB hC (hx.trans_lt hδ))
  refine ⟨τ,hτ,hδ,?_⟩
  intro V hu x hx t hp hl
  change 0 < τ at hτ
  have hbox : |x| ≤ 4*τ := by linarith
  have hseg : x ∈ Icc (-τ/4) (τ/4) := by
    rw [neg_div]
    exact abs_le.mp hx
  rw [hu.trace x hbox, hcorner x hbox]
  exact CornerDrop.drop hseg hp (rectangle hτ hbar hcorner
    (fun y hy => local_upper hB hC ht hs hm y (hy.trans_lt hδ)) hu x hbox t ⟨hp.le,hl⟩)

end IceEntropy.InsertedPlane
