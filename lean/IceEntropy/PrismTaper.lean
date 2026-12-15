module

public import IceEntropy.PrismColumn

/-! A lateral cutoff with an extra lattice spacing of clearance.
It is constant on every horizontal edge meeting the interior and on
every horizontal edge meeting the exterior. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter
noncomputable section

def Adj (p q : Raw) := |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

theorem adj_prev (p : Raw) (s : Bool) (j : Fin 3) : Adj p (p-hop s j) := by
  fin_cases j <;> cases s <;> simp [Adj,hop,sign]

structure Taper (W : ℕ) (S : Finset Raw) (η : ℝ) (χ : Raw → ℝ) : Prop where
  unit : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1
  near : ∀ p q, Adj p q → |χ p - χ q| ≤ η
  full : ∀ p ∈ S, ∀ q, Adj p q → χ q = 1
  zero : ∀ p ∉ square W, ∀ q, Adj p q → χ q = 0

theorem adj_self (p : Raw) : Adj p p := by simp [Adj]

private def margin (W : ℕ) (p : Raw) : ℤ :=
  min (min (p.1-1) ((W:ℤ)-2-p.1)) (min (p.2-1) ((W:ℤ)-2-p.2))

private theorem near_margin {p q : Raw} (h : Adj p q) (W : ℕ) :
    |margin W p - margin W q| ≤ 1 := by
  simp only [Adj,abs_le] at h ⊢
  unfold margin
  omega

private theorem zero_margin {p q : Raw} {W : ℕ} (h : p ∉ square W) (e : Adj p q) :
    margin W q ≤ 0 := by
  rw [mem_square] at h
  simp only [Adj,abs_le] at e
  unfold margin
  omega

private theorem full_margin {m P : ℕ} (hp : 0 < P) {p q : Raw}
    (h : p ∈ interior m P) (e : Adj p q) : (m:ℤ)-2 ≤ margin (side m*P) q := by
  have b := core_bounds h
  have := Nat.le_mul_of_pos_right m hp
  simp only [Adj,abs_le] at e
  rw [margin,side,span,Nat.add_mul]
  omega

private def ramp (η : ℝ) (x : ℤ) := max 0 (min 1 (x*η))

private theorem ramp_near {η : ℝ} (he : 0 < η) {x y : ℤ} (h : |x-y| ≤ 1) :
    |ramp η x-ramp η y| ≤ η := by
  have p : |(x:ℝ)-y| ≤ 1 := by exact_mod_cast h
  have u : |(x:ℝ)*η-y*η| ≤ η := by
    rw [← sub_mul,abs_mul,abs_of_pos he]
    exact mul_le_of_le_one_left he.le p
  rw [abs_le] at u ⊢
  unfold ramp
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem tapers {η : ℝ} (he : 0 < η) {P : ℕ} (hp : 0 < P) :
    ∀ᶠ m in atTop, ∃ χ, Taper (side m*P) (interior m P) η χ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/η)
  filter_upwards [eventually_ge_atTop (n+2)] with m hm
  refine ⟨fun p => ramp η (margin (side m*P) p),?_,?_,?_,?_⟩
  · intro p
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · exact fun _ _ e => ramp_near he (near_margin e _)
  · intro p h q e
    have t := full_margin hp h e
    have b : (n:ℝ) ≤ (margin (side m*P) q : ℝ) := by
      exact_mod_cast (show (n:ℤ) ≤ margin (side m*P) q by omega)
    rw [ramp,min_eq_left ((div_lt_iff₀ he).mp (hn.trans_le b)).le,max_eq_right zero_le_one]
  intro p h q e
  have b : (margin (side m*P) q : ℝ) ≤ 0 := by exact_mod_cast zero_margin h e
  exact max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg b he.le))

end
end IceEntropy.Prism
