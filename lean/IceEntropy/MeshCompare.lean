module

public import IceEntropy.MeshLower

/-! A rectangular mesh inequality derived directly from the ice
graphs. Vertical spacing is s times horizontal spacing, where s
is the side of a diamond tile. Values are measured per mesh layer. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism ThermodynamicLimit SurfaceBlocks OpenRouting
open PairGraph (bulkP)
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {σ τ : ℕ → Bool}
  {T R d : ℕ} {g K : G → ℝ} {ε M L δ β r : ℝ}

private theorem norm_eq (T P d : ℕ) (a : ℝ) :
    2*volume (T*width d) P*a = unit d P*(2*T*a) := by
  unfold unit volume
  push_cast
  ring

theorem compare (he : sIh ≤ sIc) (ht : 0 < T) (hr : 0 < R)
    (hd : 0 < d) (good : GoodSize d ε) (c : Chart x y (R*width d))
    (sign : σ 0 = true ∨ τ 0 = true)
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 15*width d*β ≤ r/2) :
    ∃ U : Flow G, Free x y (width d) σ T U ∧ U.Smooth x y T (2*β) ∧
      ∀ (V : Flow G) (η α q : ℝ), Sealed x y (width d) τ T V → V.Smooth x y T η →
      V.Margin τ T α → 0 < α → 0 < q → q ≤ 1 →
      32*width d*η ≤ q*α → 22*width d*η ≤ α/2 →
      V.value τ T g ≤ U.value σ T g +
        (2*T*(rimFrac d+ε) + r*(M+T*bulkP 0) + δ + L + T*(q*bulkP 0)) := by
  have per : Cycle (R*width d) (potential x y d g) := by
    intro v p; rw [potential,potential,c.period]
  have bound (p) : |potential x y d g p| ≤ width d*M := by
    rw [potential,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (bg _) (by positivity)
  have first : stretch d σ 0 = true ∨ stretch d τ 0 = true := by simpa [stretch] using sign
  obtain ⟨A,B,a,b,comp⟩ := periodic he ht hr hd good (stretch_reg d σ) (stretch_reg d τ)
    first per bound
  obtain ⟨U,u,w,t⟩ := upper a b (stretch_reg d σ) c hr ht ker app bg rr rr' small
  rw [bands_stretch] at u t
  refine ⟨U,u,w,?_⟩
  intro V η α q v s gap hα hq hq' sm fine
  obtain ⟨X,f,z,earn,cy,l⟩ := lower c hr ht v s gap hα hq hq' sm fine hg
  have cost := comp z earn cy
  rw [score_eq,score_eq,norm_eq,← mul_add] at cost
  have e := le_of_mul_le_mul_left cost (unit_pos _ (Nat.mul_pos hr (Nat.succ_pos _)))
  linarith only [l,t,e]

end
end IceEntropy.Mesh
