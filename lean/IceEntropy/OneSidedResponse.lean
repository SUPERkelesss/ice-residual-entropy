module

public import IceEntropy.TransverseResponse

/-!
Only the sign of the response is needed for the contradiction.
Pull a near-maximizer for the negative slab back to positive coordinates.
The positive optimum can be tested on that one field.  There is no need
to extract a second convergent sequence of full field optimizers.
-/

@[expose] public section
namespace IceEntropy.OneSidedResponse
open Filter Topology TransverseResponse
noncomputable section

/-- All estimates are on a single trial. The background upper bound
uses a zero transverse component for the negative sign. The term e
is a scaled optimization error, allowed to be zero. -/
theorem trial {b i g t F mP mM r e A B : ℝ}
    (hg : 0 < g) (ht : 0 ≤ t) (hp : F-mP ≤ g*r) (hm : mM ≤ F)
    (hA : b + g*i + t*mP ≤ A)
    (hB : B ≤ b - g*i + t*mM + g*e) (he : A ≤ B) :
    i ≤ (t*r+e)/2 := by
  apply le_of_mul_le_mul_left _ hg
  linarith only [hA,hB,he,mul_le_mul_of_nonneg_left (show mM-mP ≤ g*r by linarith) ht]

/-- Inputs from localization. Values A and B are the suprema for the
two forces. Neither equality of these values nor a sign condition on
the limiting observation z is part of the data. -/
structure Trials (t z : ℝ) where
  g : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  base : ℕ → ℝ
  I : ℕ → ℝ
  F : ℕ → ℝ
  mP : ℕ → ℝ
  mM : ℕ → ℝ
  r : ℕ → ℝ
  e : ℕ → ℝ
  positive : ∀ n, 0 < g n
  plus : ∀ n, F n - mP n ≤ g n*r n
  minus : ∀ n, mM n ≤ F n
  test : ∀ n, base n + g n*I n + t*mP n ≤ A n
  near : ∀ n, B n ≤ base n - g n*I n + t*mM n + g n*e n
  background : Tendsto r atTop (𝓝 0)
  error : Tendsto e atTop (𝓝 0)
  limit : Tendsto I atTop (𝓝 z)

theorem nonpositive {t z : ℝ} (d : Trials t z) (ht : 0 ≤ t)
    (h : ∀ n, d.A n ≤ d.B n) : z ≤ 0 := by
  have hlim : Tendsto (fun n => (t*d.r n+d.e n)/2) atTop (𝓝 0) := by
    simpa using ((d.background.const_mul t).add d.error).div_const 2
  exact le_of_tendsto_of_tendsto d.limit hlim (.of_forall fun n =>
    trial (d.positive n) ht (d.plus n) (d.minus n) (d.test n) (d.near n) (h n))

/-- Use the positive part only as a closed test on the compact
sublevel. The slab integral itself is linear in the full lifted field. -/
theorem prescribed_le {α : Type*} [TopologicalSpace α] (E I : α → ℝ)
    (v : ℕ → α → ℝ) (x₀ : α)
    (hm : Mixable E v) (hE : LowerSemicontinuous E)
    (hI : Continuous I) (hv : ∀ i, Continuous (v i))
    (hn : ∀ x, 0 ≤ E x) (hc : IsCompact {x | E x ≤ E x₀})
    (ht : ∀ i, v i x₀ = 0)
    (hu : ∀ x, E x ≤ E x₀ → (∀ i, v i x = 0) → x = x₀)
    (hlin : ∀ n : ℕ, ∀ w : ℕ → ℝ, ∀ x : α,
      (∀ y, E x + ∑ i ∈ Finset.range n, w i * v i x ≤
            E y + ∑ i ∈ Finset.range n, w i * v i y) → I x ≤ 0) :
    I x₀ ≤ 0 := by
  have hx := prescribed E (fun x => max (I x) 0) v x₀ hm hE
    (hI.max continuous_const) hv hn hc ht hu (fun n w x hy => max_eq_right (hlin n w x hy))
  exact (le_max_left (I x₀) 0).trans_eq hx

end
end IceEntropy.OneSidedResponse
