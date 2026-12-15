module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TR §3.4 along a fixed reward direction. At the grid points choose
one optimizer on each side giving the same linear reward. Telescoping
the two supporting inequalities proves equality of the values without
uniqueness of the optimizers or differentiability of the values. -/

@[expose] public section
namespace IceEntropy.CommonReward
noncomputable section

/-- Only countably many multiples of the prescribed potential are tested. -/
def Grid (t : ℝ) := ∃ n k : ℕ, 0 < n ∧ k ≤ n ∧ t = (k:ℝ)/n

def Supports (A r : ℝ → ℝ) :=
  ∀ x, Grid x → ∀ y, Grid y → A x + (y-x)*r x ≤ A y

variable {A B r : ℝ → ℝ}

/-- The finite-mesh estimate retains only the two endpoint rewards. -/
theorem telescope (a : Supports A r) (b : Supports B r) (e : A 0 = B 0)
    (n : ℕ) (hn : 0 < n) : (n:ℝ)*(A 1-B 1) ≤ r 1-r 0 := by
  let t := fun i : ℕ => (i:ℝ)/n
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have g (i : ℕ) (hi : i ≤ n) : Grid (t i) := ⟨n,i,hn,hi,rfl⟩
  have step (i : ℕ) (hi : i+1 ≤ n) :
      (n:ℝ)*((A (t (i+1))-B (t (i+1)))-(A (t i)-B (t i))) ≤ r (t (i+1))-r (t i) := by
    have h := g i (by omega)
    have k := g _ hi
    have l := a _ k _ h
    have u := b _ h _ k
    have d : t (i+1)-t i = 1/(n:ℝ) := by unfold t; push_cast; ring
    rw [← neg_sub (t (i+1)) (t i),d] at l
    rw [d] at u
    field_simp at l u
    linarith only [l,u]
  have total (i : ℕ) (hi : i ≤ n) :
      (n:ℝ)*(A (t i)-B (t i)) ≤ r (t i)-r 0 := by
    induction i with
    | zero => simp [t,e]
    | succ i ih => linarith only [ih (by omega),step i hi]
  simpa only [show t n = 1 from div_self p.ne'] using total n le_rfl

theorem equal (a : Supports A r) (b : Supports B r) (e : A 0 = B 0) : A 1 = B 1 := by
  have le {U V : ℝ → ℝ} (u : Supports U r) (v : Supports V r) (e₀ : U 0 = V 0) :
      U 1 ≤ V 1 := by
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((r 1-r 0)/(U 1-V 1)))
    obtain ⟨p,q⟩ := max_lt_iff.mp hn
    exact (telescope u v e₀ n (by exact_mod_cast p)).not_gt ((div_lt_iff₀ (sub_pos.mpr h)).mp q)
  exact le_antisymm (le a b e) (le b a e.symm)

/-- A trial has one cost and one linear pairing with the fixed potential.
The spaces of admissible trials on the two sides may be different. -/
structure Family where
  X : Type
  cost : X → ℝ
  reward : X → ℝ
  value : ℝ → ℝ
  zero : value 0 = 0
  bound : ∀ t, Grid t → ∀ x, t*reward x-cost x ≤ value t

def Common (U V : Family) : Prop :=
  ∀ t, Grid t → ∃ x y, U.value t = t*U.reward x-U.cost x ∧
    V.value t = t*V.reward y-V.cost y ∧ U.reward x = V.reward y

theorem Common.values {U V : Family} (h : Common U V) : U.value 1 = V.value 1 := by
  have at_point (t : ℝ) : ∃ z : ℝ, Grid t → ∀ s, Grid s →
      U.value t + (s-t)*z ≤ U.value s ∧ V.value t + (s-t)*z ≤ V.value s := by
    by_cases g : Grid t
    · obtain ⟨x,y,u,v,e⟩ := h t g
      refine ⟨U.reward x,fun _ s hs => ?_⟩
      constructor
      · linarith only [u,U.bound s hs x]
      · rw [e]; linarith only [v,V.bound s hs y]
    exact ⟨0,fun ht => (g ht).elim⟩
  choose r hr using at_point
  exact equal (r := r) (fun x hx y hy => (hr x hx y hy).1)
    (fun x hx y hy => (hr x hx y hy).2) (U.zero.trans V.zero.symm)

end
end IceEntropy.CommonReward
