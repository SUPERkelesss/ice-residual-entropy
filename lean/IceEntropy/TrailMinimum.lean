module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! A mark selects the leftmost minimum in a symmetric window. -/

@[expose] public section
namespace IceEntropy.TrailMinimum
open Filter

def Marked (h : ℤ → ℤ) (R : ℕ) (i : ℤ) : Prop :=
  ∀ j : ℤ, i-(R:ℤ) ≤ j → j ≤ i+(R:ℤ) →
    h i < h j ∨ h i = h j ∧ i ≤ j

variable {h : ℤ → ℤ} {R : ℕ} {m i j n : ℤ}

theorem separated (hi : Marked h R i) (hj : Marked h R j) (hne : i ≠ j) :
    (R:ℤ) < |i-j| := by
  by_contra! hclose
  rw [← Int.natCast_natAbs] at hclose
  have a := hi j (by omega) (by omega)
  have b := hj i (by omega) (by omega)
  omega

private theorem leftmost (h : ℤ → ℤ) (hm : m ≤ i) (hn : i ≤ n) :
    ∃ j : ℤ, m ≤ j ∧ j ≤ n ∧ h j ≤ h i ∧
      ∀ k : ℤ, m ≤ k → k ≤ n → h j < h k ∨ h j = h k ∧ j ≤ k := by
  let S := Finset.Icc m n
  have hi : i ∈ S := Finset.mem_Icc.mpr ⟨hm,hn⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image S h ⟨i,hi⟩
  let T := S.filter fun k => h k = h p
  have ht : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  let j := T.min' ht
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp (T.min'_mem ht)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  refine ⟨j,h₁,h₂,he.le.trans (hmin i hi),?_⟩
  intro k hk hk'
  have hs : k ∈ S := Finset.mem_Icc.mpr ⟨hk,hk'⟩
  rcases (hmin k hs).lt_or_eq with lt|eq
  · exact .inl (he.trans_lt lt)
  · exact .inr ⟨he.trans eq,T.min'_le k (Finset.mem_filter.mpr ⟨hs,eq.symm⟩)⟩

theorem exists_mark (hm : m ≤ i) (hn : i ≤ n)
    (left : ∀ k : ℤ, m-(R:ℤ) ≤ k → k < m → h i < h k)
    (right : ∀ k : ℤ, n < k → k ≤ n+(R:ℤ) → h i < h k) :
    ∃ j : ℤ, m ≤ j ∧ j ≤ n ∧ Marked h R j ∧ h j ≤ h i := by
  obtain ⟨j,hj,hj',he,hw⟩ := leftmost h hm hn
  refine ⟨j,hj,hj',?_,he⟩
  intro k hk hk'
  rcases lt_or_ge k m with hl|hl
  · exact .inl (he.trans_lt (left k (by omega) hl))
  rcases lt_or_ge n k with hr|hr
  · exact .inl (he.trans_lt (right k hr (by omega)))
  exact hw k hl hr

theorem unique_mark (hi : ∀ R, Marked h R i) (hj : ∀ R, Marked h R j) : i = j := by
  by_contra hn
  have hs := separated (hi (i-j).natAbs) (hj _) hn
  rw [Int.natCast_natAbs] at hs
  exact lt_irrefl _ hs

theorem exists_unique_mark (left : ∀ᶠ k in atBot, h i < h k)
    (right : ∀ᶠ k in atTop, h i < h k) :
    ∃! j : ℤ, ∀ R, Marked h R j := by
  obtain ⟨m,hl⟩ := eventually_atBot.mp left
  obtain ⟨n,hr⟩ := eventually_atTop.mp right
  have hm : m ≤ i := le_of_not_gt fun hmi => (lt_irrefl _ (hl i hmi.le))
  have hn : i ≤ n := le_of_not_gt fun hin => (lt_irrefl _ (hr i hin.le))
  obtain ⟨j,_,_,he,hw⟩ := leftmost h hm hn
  have all : ∀ R, Marked h R j := by
    intro R k _ _
    rcases lt_or_ge k m with a|a
    · exact .inl (he.trans_lt (hl k a.le))
    rcases lt_or_ge n k with b|b
    · exact .inl (he.trans_lt (hr k b.le))
    exact hw k a b
  exact ⟨j,all,fun _ other => unique_mark other all⟩

end IceEntropy.TrailMinimum
