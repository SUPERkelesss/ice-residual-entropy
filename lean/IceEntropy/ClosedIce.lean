module

public import IceEntropy.FourierVertex
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
A closed bipartite four-regular multigraph is a bijection between the
ports at the V and U sublattices. On every edge x=true means V to U.
At both ends the ice condition is exactly two true ports. This file
derives the global normalization for every wiring, including a torus
with repeated neighbours, by factoring the finite Fourier transform.
-/

@[expose] public section
namespace IceEntropy.ClosedIce
open ColorVertex FourierVertex Finset
noncomputable section

abbrev Routing (N : Type*) := Equiv.Perm (N × Fin 4)

variable {N : Type*}

def send (e : Routing N) : (N → Ports) ≃ (N → Ports) :=
  (Equiv.curry N (Fin 4) Bool).symm.trans
    ((e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry N (Fin 4) Bool))

theorem send_apply (e : Routing N) (x : N → Ports) (v : N) (i : Fin 4) :
    send e x v i = x (e.symm (v,i)).1 (e.symm (v,i)).2 := rfl

variable [Fintype N]

def weight (F : Ports → ℝ) (x : N → Ports) : ℝ := ∏ i, F (x i)

def wave (s : Bool) (x y : N → Ports) : ℂ := ∏ i, ∏ k, phase s (x i k) (y i k)

theorem permute (s : Bool) (e : Routing N) (x y : N → Ports) :
    wave s (send e x) (send e y) = wave s x y := by
  have eq := e.symm.prod_comp (fun p => phase s (x p.1 p.2) (y p.1 p.2))
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at eq
  exact eq

variable [DecidableEq N]

def partition (e : Routing N) (F : Ports → ℝ) : ℝ :=
  ∑ x, weight F x * weight F (send e x)

theorem orthogonal (x z : N → Ports) :
    ∑ y, wave true x y * wave false z y =
      if x = z then ((2:ℂ)^4)^(Fintype.card N) else 0 := by
  have loc (j : N) :
      ∑ y : Ports, ∏ i, phase true (x j i) (y i) * phase false (z j i) (y i) =
        if x j = z j then (2:ℂ)^4 else 0 := by
    rw [← Fintype.prod_sum (fun i y => phase true (x j i) y * phase false (z j i) y)]
    simp_rw [wire]
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  unfold wave
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (y : Ports) => ∏ i, phase true (x j i) (y i) *
    phase false (z j i) (y i))]
  simp_rw [loc]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

theorem transform (s : Bool) (y : N → Ports) :
    ∑ x, (weight ice x : ℂ) * wave s x y =
      (2:ℂ)^Fintype.card N * weight w y := by
  have h := Fintype.prod_sum (fun i (x : Ports) => (ice x : ℂ) *
    ∏ k, phase s (x k) (y i k))
  simp_rw [vertex] at h
  simpa only [weight,wave, Complex.ofReal_prod, prod_mul_distrib,
    prod_const,card_univ] using h.symm

private theorem double (x : N → Ports) (e : Routing N) :
    ∑ y, wave true x y * ((2:ℂ)^Fintype.card N * weight w (send e y)) =
      ((2:ℂ)^4)^Fintype.card N * weight ice (send e x) := by
  simp_rw [← transform false, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (z : N → Ports) :
      ∑ y, wave true x y * ((weight ice z : ℂ) * wave false z (send e y)) =
        weight ice z * (if send e x = z then ((2:ℂ)^4)^Fintype.card N else 0) := by
    rw [← orthogonal, ← Equiv.sum_comp (send e)
      (fun u => wave true (send e x) u * wave false z u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [permute,mul_left_comm]
  simp_rw [h, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq,ite_eq_left (mem_univ _), mul_comm]

theorem contraction (e : Routing N) :
    (2:ℂ) ^ Fintype.card N * 2 ^ Fintype.card N * partition e w =
      ((2:ℂ)^4)^Fintype.card N * partition e ice := by
  unfold partition
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  let c := (2:ℂ)^Fintype.card N
  calc
    _ = ∑ y, (∑ x, (weight ice x : ℂ) * wave true x y) *
            (c * weight w (send e y)) := by
      simp_rw [transform]
      apply Finset.sum_congr rfl
      intro y _
      unfold c
      ring
    _ = ∑ x, (weight ice x : ℂ) *
          (∑ y, wave true x y * (c * weight w (send e y))) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      unfold c
      simp_rw [double]
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- There are 2|N| vertices. The extra 2 per vertex is constant across
all ice-I stacking words, independent of the three periods. -/
theorem color_to_arrow (e : Routing N) :
    partition e w = 2 ^ (2 * Fintype.card N) * partition e ice := by
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀
    (show (2:ℂ)^Fintype.card N * 2^Fintype.card N ≠ 0 from
      mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero))
  rw [contraction, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  omega

end
end IceEntropy.ClosedIce
