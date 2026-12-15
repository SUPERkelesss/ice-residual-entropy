module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Minimization of the square slice by averaging two coordinates.
The first averaging can take place on an edge. The second always
has its spectator coordinate in the interior.
-/

public section
namespace IceEntropy.SquareCost
open Set
noncomputable section

abbrev Cost := ℝ → ℝ → ℝ → ℝ → ℝ
def J : Set ℝ := Icc (-(1/2)) (1/2)

def Feasible (x y z t : ℝ) : Prop :=
  x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ z ∈ Icc (0 : ℝ) 1 ∧
  t ∈ Icc (0 : ℝ) 1 ∧ x + y + z + t = 2

def D (C : Cost) (b w : ℝ) : ℝ :=
  C (1/2 - w) (1/2 + (w-b)/2) (1/2 + (w-b)/2) (1/2 + b)

theorem feasible {b w : ℝ} (hb : b ∈ J) (hw : w ∈ J) :
    Feasible (1/2 - w) (1/2 + (w-b)/2) (1/2 + (w-b)/2) (1/2 + b) := by
  obtain ⟨bl,bu⟩ := hb
  obtain ⟨wl,wu⟩ := hw
  unfold Feasible
  simp only [mem_Icc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith

/-- Swap symmetry and midpoint convexity give the first inequality.
Cyclic symmetry moves the spectator to the front. -/
structure Averaging (C : Cost) : Prop where
  pair : ∀ x y z t : ℝ, Feasible x y z t →
    C z ((x+y)/2) ((x+y)/2) t ≤ C x y z t ∧
    (x ≠ y → z ∈ Ioo (0 : ℝ) 1 → C z ((x+y)/2) ((x+y)/2) t < C x y z t)

variable {C : Cost} {b w : ℝ}

theorem step (h : Averaging C) (hb : b ∈ J) (hw : w ∈ J) :
    D C b ((b-w)/2) ≤ D C b w ∧
    (w ≠ b/3 → 1/2 + (w-b)/2 ∈ Ioo (0 : ℝ) 1 → D C b ((b-w)/2) < D C b w) := by
  obtain ⟨hle,hlt⟩ := h.pair _ _ _ _ (feasible hb hw)
  unfold D
  rw [show 1/2 - (b-w)/2 = 1/2 + (w-b)/2 by ring,
      show 1/2 + ((b-w)/2-b)/2 = (1/2 - w + (1/2 + (w-b)/2))/2 by ring]
  exact ⟨hle, fun hn => hlt (fun he => hn (by linarith))⟩

theorem descent (h : Averaging C) (hb : b ∈ J) (hw : w ∈ J) (hne : w ≠ b/3) :
    ∃ v ∈ J, D C b v < D C b w := by
  have bounds := And.intro hb hw
  obtain ⟨⟨bl,bu⟩,⟨wl,wu⟩⟩ := bounds
  have hu : (b-w)/2 ∈ J := by constructor <;> linarith
  refine ⟨(b-(b-w)/2)/2, by constructor <;> linarith, ?_⟩
  exact lt_of_lt_of_le ((step h hb hu).2 (fun he => hne (by linarith))
    (by constructor <;> linarith)) (step h hb hw).1

theorem unique_min (h : Averaging C) (hb : b ∈ J) (hc : ContinuousOn (D C b) J) :
    b/3 ∈ J ∧ ∀ w ∈ J, w ≠ b/3 → D C b (b/3) < D C b w := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨b,hb⟩ hc
  have he : u = b/3 := by
    by_contra hn
    obtain ⟨v,hv,hlt⟩ := descent h hb hu hn
    exact (hm hv).not_gt hlt
  subst u
  refine ⟨hu, fun w hw hn => ?_⟩
  obtain ⟨v,hv,hlt⟩ := descent h hb hw hn
  exact lt_of_le_of_lt (hm hv) hlt

end
end IceEntropy.SquareCost
