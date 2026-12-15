module

public import IceEntropy.MeshEstimate

/-! The price is asymptotically submodular for every stack, without
any assumption on the ordering of the bulk entropies. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {L H d N : ℕ} {C η : ℝ} {f g : Space L N → ℝ}

theorem inf_contract {a b c d w : ℝ} (h : |a-b| ≤ w) (e : |c-d| ≤ w) :
    |min a c - min b d| ≤ w := by
  rw [abs_le] at h e ⊢
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem sup_contract {a b c d w : ℝ} (h : |a-b| ≤ w) (e : |c-d| ≤ w) :
    |max a c - max b d| ≤ w := by
  rw [abs_le] at h e ⊢
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem Test.inf (a : Test L N C f) (b : Test L N C g) : Test L N C (f ⊓ g) := by
  refine ⟨fun p => ?_, fun p v hv => inf_contract (a.2 p v hv) (b.2 p v hv)⟩
  rw [Pi.inf_apply,min_def]
  split <;> first | exact a.1 p | exact b.1 p

theorem Test.sup (a : Test L N C f) (b : Test L N C g) : Test L N C (f ⊔ g) := by
  refine ⟨fun p => ?_, fun p v hv => sup_contract (a.2 p v hv) (b.2 p v hv)⟩
  rw [Pi.sup_apply,max_def]
  split <;> first | exact a.1 p | exact b.1 p

def Submod (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N →
    ∀ (σ : ℕ → Bool) {f g : Space L N → ℝ}, Test L N C f → Test L N C g →
      action L H d N σ (f ⊓ g) + action L H d N σ (f ⊔ g) ≤
        action L H d N σ f + action L H d N σ g + N*η

theorem Tracks.submod [NeZero L] (h : Tracks L H d N C (η/4)) : Submod L H d N C η := by
  intro inst odd dvd σ f g a b
  have e := h odd dvd σ
  obtain ⟨m,hm,hl,hu,hf,hg⟩ := ((eventually_gt_atTop 0).and
    ((e _ (a.inf b)).and ((e _ (a.sup b)).and ((e _ a).and (e _ b))))).exists
  linarith only [(abs_le.mp hl).1,(abs_le.mp hu).1,(abs_le.mp hf).2,(abs_le.mp hg).2,
    readLaw_submod (X L N) (Y L N) (stretch d σ) (H*N) (L*N) hm f g]

theorem submod (L : ℕ) [NeZero L] (hc : 0 ≤ C) (he : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ d in atTop, ∀ᶠ N in atTop, Submod L H d N C η :=
  (moment L hc (show 0 < η/4 by positivity)).mono fun _ h =>
    h.mono fun _ e => e.mono fun _ q => q.submod

end
end IceEntropy.Mesh
