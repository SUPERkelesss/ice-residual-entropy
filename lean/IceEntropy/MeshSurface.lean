module

public import IceEntropy.MeshPrice

/-! Discrete surface identity under equality of the bulk entropy
rates. Error divided by the resolution tends to zero in the indicated
order. At each admissible resolution this is uniform over both stacks
and over the test class. No restriction on the first signs remains. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

open ThermodynamicLimit
variable {C η : ℝ} {L H d N : ℕ} [NeZero L]

abbrev action (L H d N : ℕ) [NeZero L] [NeZero N] (σ : ℕ → Bool) (g : Space L N → ℝ) :=
  price (X L N) (Y L N) (stretch d σ) (H*N) g

def Tied (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N →
    ∀ (σ τ : ℕ → Bool) (g : Space L N → ℝ), Test L N C g →
      |action L H d N σ g - action L H d N τ g| ≤ N*η

theorem tie (a : Resolved L H d N C (η/4)) (b : CanSeal L H N C (η/4)) :
    Tied L H d N C η := by
  intro inst odd dvd σ τ g hg
  have comp (s t : ℕ → Bool) (sign : s 0 = true ∨ t 0 = true) :
      action L H d N t g ≤ action L H d N s g + N*(η/2) := by
    obtain ⟨U,f,h⟩ := a odd dvd s t sign g hg
    obtain ⟨V,v,e⟩ := b hg f
    apply price_le
    intro W w
    unfold action
    linarith only [h W w,e,v.le_price g]
  let p : ℕ → Bool := fun _ => true
  rw [abs_sub_le_iff]
  constructor
  · linarith only [comp p σ (.inl rfl),comp τ p (.inr rfl)]
  linarith only [comp p τ (.inl rfl),comp σ p (.inr rfl)]

theorem surface (he : sIh ≤ sIc) (L : ℕ) [NeZero L] (hc : 0 ≤ C) (hp : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ d in atTop, ∀ᶠ N in atTop, Tied L H d N C η := by
  have q : 0 < η/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,free_to_sealed L hc q] with H hh b
  filter_upwards [finite_height he L hh hc q] with d a
  filter_upwards [a,b] with N r s
  exact tie r s

end
end IceEntropy.Mesh
