module

public import IceEntropy.MeshPenalty

/-! Linearization at a penalized maximizer transfers the surface
inequality without an additional error, even at nonsmooth points
of the entropy density. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {U V : Flow G}
  {N T d : ℕ} {σ τ : ℕ → Bool} {f : G → ℝ} {C η : ℝ} {q : Penalty G}

theorem Wins.support (h : Wins N x y σ T f q.cost U) (v : Sealed x y 1 σ T V) :
    net N V σ T (f-q.grad (U.b 0)) ≤ net N U σ T (f-q.grad (U.b 0)) := by
  obtain ⟨D,_,e⟩ := q.quad (U.b 0) (V.b 0)
  rw [net_adjust,net_adjust]
  by_contra! a
  obtain ⟨r,hr,hr',small⟩ := small_factor D (half_pos (sub_pos.mpr a))
  have p := h.2 _ (h.1.blend v hr.le hr')
  have eq := e r
  rw [dot_sub] at eq
  rw [show (blend r U V).b 0 = chord r (U.b 0) (V.b 0) from rfl,eq] at p
  linarith only [p,blend_net N h.1.ok v.ok hr.le hr' f,
    mul_le_mul_of_nonneg_left small hr.le,mul_lt_mul_of_pos_left a hr]

variable [NeZero N]

theorem Wins.realize (h : Wins N x y σ T f q.cost U) :
    optimum N x y σ T (f-q.grad (U.b 0)) = net N U σ T (f-q.grad (U.b 0)) :=
  le_antisymm (optimum_le fun _ v => h.support v) (h.1.le_optimum _ _)

theorem Rules.transfer (a : Rules N x y T d C η)
    (h : Wins N x y (stretch d σ) T f q.cost U)
    (b : Budget N x y C (f-q.grad (U.b 0))) (v : Sealed x y 1 (stretch d τ) T V) :
    net N V (stretch d τ) T f - q.cost (V.b 0) ≤
      net N U (stretch d σ) T f - q.cost (U.b 0) + η := by
  have e := (abs_sub_le_iff.mp (a.tie τ σ b)).1
  rw [h.realize] at e
  have le := (v.le_optimum N _).trans (sub_le_iff_le_add'.mp e)
  rw [net_adjust,net_adjust] at le
  have m := q.minor (U.b 0) (V.b 0)
  rw [dot_sub] at m
  linarith only [le,m]

theorem Wins.derivative (h : Wins N x y σ T f q.cost U) (g : G → ℝ) :
    let p := f-q.grad (U.b 0)
    optimum N x y σ T p + dot (g-p) (U.b 0) ≤ optimum N x y σ T g := by
  dsimp only
  rw [h.realize,← net_diff N U σ T]
  linarith only [h.1.le_optimum N g]

end
end IceEntropy.Mesh
