module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Plane corners §1. The admissible class contains only finite-energy
competitors. The gradient redistribution and translation invariance of
the concrete integral enter as hypotheses. -/

public section
namespace IceEntropy.FiberOrder

variable {B L : Type*} {A : B → L → Prop} {E : L → ℝ}

structure UniqueMin (A : B → L → Prop) (E : L → ℝ) (b : B) (u : L) : Prop where
  feasible : A b u
  minimal : ∀ v, A b v → E u ≤ E v
  unique : ∀ v, A b v → E v = E u → v = u

/-- For function lattices, inf and sup are pointwise min and max. -/
def Exchange [Preorder B] [Lattice L] (A : B → L → Prop) (E : L → ℝ) : Prop :=
  ∀ ⦃b c u v⦄, b ≤ c → A b u → A c v →
    A b (u ⊓ v) ∧ A c (u ⊔ v) ∧ E (u ⊓ v) + E (u ⊔ v) ≤ E u + E v

theorem compare_min [Preorder B] [Lattice L] (hex : Exchange A E)
    {b c : B} {u v : L} (hbc : b ≤ c)
    (hu : UniqueMin A E b u) (hv : UniqueMin A E c v) : u ≤ v := by
  obtain ⟨hinf, hsup, hsum⟩ := hex hbc hu.feasible hv.feasible
  have hi := hu.minimal _ hinf
  have hs := hv.minimal _ hsup
  exact inf_eq_left.mp (hu.unique _ hinf (by linarith))

/-- Horizontal and vertical translations of a solution remain solutions
for the translated data. Z may be the nonnegative half-line. -/
theorem slope_bounds {Z : Type*}
    {Adm : (ℝ → ℝ) → (ℝ → Z → ℝ) → Prop} {energy : (ℝ → Z → ℝ) → ℝ}
    {b : ℝ → ℝ} {H : ℝ → Z → ℝ}
    (hex : Exchange Adm energy)
    (hmin : UniqueMin Adm energy b H)
    (hshift : ∀ h : ℝ, 0 ≤ h → UniqueMin Adm energy
      (fun x => b (x + h)) (fun x z => H (x + h) z))
    (hlift : ∀ t : ℝ, 0 ≤ t → UniqueMin Adm energy
      (fun x => b x + t) (fun x z => H x z + t))
    (hbottom : ∀ x h : ℝ, 0 ≤ h → b x ≤ b (x + h) ∧ b (x + h) ≤ b x + h / 2)
    (x h : ℝ) (hh : 0 ≤ h) (z : Z) :
    0 ≤ H (x + h) z - H x z ∧ H (x + h) z - H x z ≤ h / 2 := by
  have hs := hshift h hh
  have ht := hlift (h / 2) (by linarith)
  have lo := compare_min hex (fun y => (hbottom y h hh).1) hmin hs x z
  have hi := compare_min hex (fun y => (hbottom y h hh).2) hs ht x z
  exact ⟨sub_nonneg.mpr lo, sub_le_iff_le_add'.mpr hi⟩

end IceEntropy.FiberOrder
