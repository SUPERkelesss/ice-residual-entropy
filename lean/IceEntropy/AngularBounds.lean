module

public import IceEntropy.AngularSupport
public import Mathlib.Tactic.NormNum

/-! Pointwise dual bounds for the tent in PC §4. The density is tested
on the full centered square, including negative coordinate variations.
Only the supporting point lies in its nonnegative quadrant. -/

@[expose] public section
namespace IceEntropy.AngularBounds
open Set AngularSupport
noncomputable section

variable {s A G M D p q : ℝ}

/-- The combination bound and one-sided bounds suffice even when
s is negative. No separate upper bound on A is needed. -/
theorem scalar (hs : s ∈ Icc (-2 : ℝ) 2) (hk : |A+s*G| ≤ M)
    (ha : -M ≤ A) (hg : -M ≤ G) (near : s ≤ 1/4 → G ≤ M) :
    |A| ≤ 10*M ∧ |G| ≤ 10*M := by
  have hm := (abs_nonneg _).trans hk
  have hub := (abs_le.mp hk).2
  have prod : -(2*M) ≤ s*G := by
    rcases le_total 0 s with h | h
    · linarith [mul_le_mul_of_nonneg_left hg h, mul_le_mul_of_nonneg_right hs.2 hm]
    · linarith [mul_le_mul_of_nonpos_left (near (by linarith)) h,
        mul_le_mul_of_nonneg_right hs.1 hm]
  have gu : G ≤ 8*M := by
    rcases le_total s (1/4) with h | h
    · linarith [near h]
    rcases le_total G 0 with hn | hn
    · linarith
    linarith [mul_le_mul_of_nonneg_right h hn]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- On the zero-slope half-line, two absolute bounds alone control K. -/
theorem negative_combination (hs : s ∈ Icc (-2 : ℝ) 0)
    (ha : |A| ≤ M) (hg : |G| ≤ M) : |A+s*G| ≤ 3*M := by
  have hm := (abs_nonneg _).trans hg
  have h : |s| ≤ 2 := abs_le.mpr ⟨hs.1,by linarith [hs.2]⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul h hg (abs_nonneg _) (by norm_num)]

def square : Set Point := Icc (-(1/2),-(1/2)) (1/2,1/2)

def Oscillation (L : Point → ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ square, ∀ y ∈ square, L x - L y ≤ D

def Support (L : Point → ℝ) (p q A G : ℝ) : Prop :=
  ∀ x ∈ square, L (p,q) + A*(x.1-p) + G*(x.2-q) ≤ L x

variable {L : Point → ℝ}

private theorem test (osc : Oscillation L D) (sup : Support L p q A G)
    (hp : p ∈ Icc (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) (1/2))
    (a b : ℝ) (h₁ : -(1/2) ≤ p+a) (h₂ : p+a ≤ 1/2)
    (h₃ : -(1/2) ≤ q+b) (h₄ : q+b ≤ 1/2) : A*a + G*b ≤ D := by
  have h : (p+a,q+b) ∈ square := ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩
  have h' : (p,q) ∈ square :=
    ⟨⟨by change -(1/2 : ℝ) ≤ p; linarith [hp.1],
      by change -(1/2 : ℝ) ≤ q; linarith [hq.1]⟩,⟨hp.2,hq.2⟩⟩
  have ht := sup _ h
  dsimp only at ht
  linarith [osc _ h _ h']

/-- At the origin use both signs of each full half-unit variation. -/
theorem zero_slope (osc : Oscillation L D) (sup : Support L 0 0 A G) :
    |A| ≤ 2*D ∧ |G| ≤ 2*D := by
  have h := test osc sup (by norm_num) (by norm_num)
  have a := h (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := h (-1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := h 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := h 0 (-1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem tent (hs : s ∈ Icc (-2 : ℝ) 2) (hk : |A+s*G| ≤ M)
    (osc : Oscillation L D) (sup : Support L p q A G)
    (neg : s < 0 → p = 0 ∧ q = 0)
    (pos : 0 ≤ s → p ∈ Icc (0 : ℝ) (1/2) ∧ q ∈ Icc (0 : ℝ) (min (s/2) (1/2))) :
    |A| ≤ 10*(M+4*D) ∧ |G| ≤ 10*(M+4*D) := by
  have hm := (abs_nonneg _).trans hk
  have hd : 0 ≤ D := by
    have h0 : ((0,0) : Point) ∈ square := by
      exact ⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩
    simpa using osc _ h0 _ h0
  rcases lt_or_ge s 0 with hn|hn
  · obtain ⟨rfl,rfl⟩ := neg hn
    obtain ⟨ha,hg⟩ := zero_slope osc sup
    exact ⟨by linarith,by linarith⟩
  obtain ⟨⟨pl,pu⟩,ql,hq⟩ := pos hn
  obtain ⟨qs,qu⟩ := le_min_iff.mp hq
  have h := test osc sup ⟨pl,pu⟩ ⟨ql,qu⟩
  apply scalar hs (hk.trans (show M ≤ M+4*D by linarith))
  · linarith [h (-1/4) 0 (by linarith) (by linarith) (by linarith) (by linarith)]
  · linarith [h 0 (-1/4) (by linarith) (by linarith) (by linarith) (by linarith)]
  · intro hs'
    linarith [h 0 (1/4) (by linarith) (by linarith) (by linarith) (by linarith)]

end
end IceEntropy.AngularBounds
