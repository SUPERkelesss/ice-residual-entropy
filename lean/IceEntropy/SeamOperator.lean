module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Linarith

/-! A two-mask skew insertion and its extension by the spectator identity. -/

@[expose] public section
namespace IceEntropy.SeamOperator

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {M : Type*} [DecidableEq M] (a b : M)

def seam : Matrix M M ℝ := single a b 1 - single b a 1

theorem seam_skew : (seam a b)ᴴ = -seam a b := by
  rw [seam, conjTranspose_sub, conjTranspose_single, conjTranspose_single, star_one, neg_sub]

variable (S : Type*) [DecidableEq S]

def block : Matrix (M × S) (M × S) ℝ := seam a b ⊗ₖ (1 : Matrix S S ℝ)

theorem block_skew : (block a b S)ᴴ = -block a b S := by
  rw [block, conjTranspose_kronecker, seam_skew, conjTranspose_one]
  ext ⟨i, s⟩ ⟨j, t⟩
  simp

variable [Fintype M]

private theorem gram_idem (hab : a ≠ b) :
    let P := (seam a b)ᴴ * seam a b
    P * P = P := by
  simp [seam, sub_mul, mul_sub, hab, hab.symm,
    add_mul, mul_add]

private theorem contraction {N : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N N ℝ) (h : (Cᴴ * C) * (Cᴴ * C) = Cᴴ * C) : ‖C‖ ≤ 1 := by
  let P := Cᴴ * C
  have hs : star P = P := by rw [Matrix.star_eq_conjTranspose]; simp [P]
  have hn := CStarRing.norm_star_mul_self (x := P)
  rw [hs, show P * P = P from h] at hn
  have hp : ‖P‖ ≤ 1 := by nlinarith
  have hc : ‖P‖ = ‖C‖ * ‖C‖ := by
    rw [show P = star C * C by rw [Matrix.star_eq_conjTranspose],
      CStarRing.norm_star_mul_self]
  nlinarith

theorem seam_norm_le (hab : a ≠ b) : ‖seam a b‖ ≤ 1 :=
  contraction _ (gram_idem a b hab)

theorem trace_seam_mul (X : Matrix M M ℝ) :
    (seam a b * X).trace = X b a - X a b := by
  simp [seam, sub_mul, trace_sub, trace_single_mul]

variable [Fintype S]

theorem block_norm_le (hab : a ≠ b) : ‖block a b S‖ ≤ 1 := by
  apply contraction
  rw [block, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    one_mul, ← mul_kronecker_mul, one_mul]
  exact congrArg (fun P => P ⊗ₖ (1 : Matrix S S ℝ)) (gram_idem a b hab)

theorem trace_block_mul (X : Matrix (M × S) (M × S) ℝ) :
    (block a b S * X).trace = ∑ s, (X (b,s) (a,s) - X (a,s) (b,s)) := by
  have he : block a b S = ∑ s : S,
      (single (a,s) (b,s) 1 - single (b,s) (a,s) 1 : Matrix (M × S) (M × S) ℝ) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single s]
    · by_cases h : s = t <;>
        simp only [block, seam, kronecker_apply, Matrix.single_apply, Matrix.one_apply,
          Matrix.sub_apply, Prod.mk.injEq, h] <;> simp
    · intro u _ hu
      simp [hu]
    · simp
  rw [he, Finset.sum_mul, trace_sum]
  simp [sub_mul, trace_sub, trace_single_mul]

end IceEntropy.SeamOperator
