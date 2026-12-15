module

public import IceEntropy.PrismCut

/-! Inserting a periodic trial in a square, without changing its
entropy credits on any of the complete interior periods. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter OpenRouting
open PairGraph (domain Tilt bulkP)
noncomputable section

variable {m H P W T R d : ℕ} {S : Finset Raw} {δ η : ℝ} {σ : ℕ → Bool}
  {A : Rows} {χ : Raw → ℝ}

theorem Supported.valid (a : Supported σ H W A) : Valid σ H W A :=
  ⟨fun _ _ _ _ _ => a.ok _ _ _,fun k _ p _ j _ => a.hor k p j,fun k _ p _ => a.ver k p⟩

theorem Trial.cut_ok (a : Trial σ H P A) (t : Taper W S η χ) (he : 0 ≤ η)
    (hδ : H*η ≤ δ) (gap : ∀ k p b j, |A k p b j - 1/2| ≤ 1/2-δ) :
    Supported σ H W (cut σ H A χ) := by
  refine ⟨fun k p b => ⟨fun j => ?_,a.cut_sum _ _ _ _⟩,a.cut_hor χ,a.cut_ver χ,?_⟩
  · have bd (q : Raw) (i : Fin 4) (e : ℝ) (bar : |e| ≤ H*η) :
        0 ≤ shrink (χ q) (A k p b i) + e ∧ shrink (χ q) (A k p b i) + e ≤ 1 := by
      have l := (mul_le_of_le_one_left (abs_nonneg (A k p b i - 1/2)) (t.unit q).2).trans
        (gap k p b i)
      rw [← abs_of_nonneg (t.unit q).1,← abs_mul,abs_le] at l
      unfold shrink
      constructor <;> linarith only [l,abs_le.mp bar,hδ]
    have mid (q : Raw) (i : Fin 4) : 0 ≤ shrink (χ q) (A k p b i) ∧
        shrink (χ q) (A k p b i) ≤ 1 := by
      simpa using bd q i 0 (by rw [abs_zero]; positivity)
    fin_cases j
    · simpa [cut,sub_eq_add_neg] using bd p 0 (-adjust σ H A χ (k+1) p)
        (by rw [abs_neg]; exact a.adjust_bound t he _ _)
    · cases b <;> simp [cut] <;> apply mid
    · cases b <;> simp [cut] <;> apply mid
    · exact bd p 3 _ (a.adjust_bound t he _ _)
  intro k p h b j
  by_cases hk : k < H
  · have hp : p ∉ square W := fun hp => h (mem_product.mpr ⟨mem_range.mpr hk,hp⟩)
    rw [cut_const (t.zero p hp)]
    simp [shrink]
  exact a.cut_above _ (le_of_not_gt hk) _ _ _

theorem Trial.cut_exists (a : Trial σ H P A) (hp : 0 < P) :
    ∀ᶠ m in atTop, ∃ X, Supported σ H (side m*P) X ∧ ∀ p ∈ interior m P, ∀ k, X k p = A k p := by
  obtain ⟨δ,hδ,gap⟩ := a.margin
  let η := δ / (H+1)
  have he : 0 < η := by unfold η; positivity
  have le : H*η ≤ δ := by
    rw [show η = _ from rfl,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < H+1)]
    linarith
  filter_upwards [tapers he hp] with m t
  obtain ⟨χ,hχ⟩ := t
  refine ⟨_,a.cut_ok hχ he.le le gap,?_⟩
  intro p h k
  funext b j
  rw [cut_const (hχ.full p h),shrink]
  ring

end
end IceEntropy.Prism
