module

public import IceEntropy.LagMixture

/-! Two transverse components carry one conserved current through their arithmetic mean. The signs on the two components may coincide or differ. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
noncomputable section

structure Split (N : ℕ) where
  b : ℕ → ZMod N → ℝ
  a : ℕ → ZMod N → ℝ
  v : ℕ → ZMod N → ℝ

variable {N T k m s i : ℕ} [NeZero N] {σ τ : ℕ → Bool}
  {A : Split N} {V : Flow (ZMod N)} {r ε c : ℝ} {R : ℝ → ℝ → ℝ} {F M U : P → ℝ}

def mid (A : Split N) (k : ℕ) (p : ZMod N) := (A.a k p+A.v k p)/2

structure Good (T : ℕ) (A : Split N) : Prop where
  mass : (𝔼 p, A.b 0 p) = 0
  bound : ∀ k ≤ T, ∀ p, |A.b k p| ≤ 1/2
  left : ∀ k < T, ∀ p, |A.a k p| ≤ 1/2
  right : ∀ k < T, ∀ p, |A.v k p| ≤ 1/2
  div : ∀ k < T, ∀ p, A.b k p = A.b (k+1) p + diff 1 (mid A k) p

def portion (b q : ℕ → ZMod N → ℝ) (σ : ℕ → Bool) (k : ℕ) :=
  𝔼 x, toll (σ k) (b (k+1) x) (q k x)

def subtotal (b q : ℕ → ZMod N → ℝ) (σ : ℕ → Bool) (T : ℕ) :=
  ∑ k ∈ range T, portion b q σ k

def payment (A : Split N) (σ τ : ℕ → Bool) (T : ℕ) :=
  (subtotal A.b A.a σ T + subtotal A.b A.v τ T)/2

theorem paid (A : Split N) (σ τ : ℕ → Bool) (T : ℕ) :
    payment A σ τ T =
      ∑ k ∈ range T, 𝔼 x, share (σ k) (τ k) (A.b (k+1) x) (A.a k x) (A.v k x) := by
  simp only [payment,subtotal,portion,share,← expect_div,expect_add_distrib,sum_add_distrib,
    ← sum_div]

def duplicate (V : Flow (ZMod N)) : Split N := ⟨V.b,V.q,V.q⟩

theorem from_signed (d : Sealed 0 1 1 σ T V) :
    Good T (duplicate V) ∧ payment (duplicate V) σ σ T ≤ energy V σ T := by
  refine ⟨⟨d.mass (Nat.zero_le _),fun _ h => d.toFree.bound h,
    fun _ h p => (d.ok.bounds h p).2.2,fun _ h p => (d.ok.bounds h p).2.2,?_⟩,?_⟩
  · intro k hk p
    have e := d.div k hk p
    simp only [diff,sub_zero,sub_self,zero_add,one_mul] at e
    simp only [duplicate,diff,mid]
    linarith only [e]
  rw [paid,energy]
  refine sum_le_sum fun k hk => expect_le_expect fun p _ => ?_
  simp only [duplicate,same]
  exact reduce (d.ok k (mem_range.mp hk) p)

end
end IceEntropy.Lag
