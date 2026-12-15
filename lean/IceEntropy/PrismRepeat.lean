module

public import IceEntropy.PrismCollar

/-! Transfer the entropy earned by a single period to all the
interior periods. No condition on the oscillation in the collar. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset OpenRouting Filter
open PairGraph (bulkP)
noncomputable section

def extendFee (m P : ℕ) (f : ℕ → Raw → ℝ) (k : ℕ) (p : Raw) :=
  if p ∈ interior m P then f k p else bulkP 0

variable {m P T R d : ℕ} {σ : ℕ → Bool} {A X : Rows} {f : ℕ → Raw → ℝ}

theorem Earns.repeat (a : Trial σ (T*width d) (R*width d) A)
    (earn : Earns σ T R d A f) (per : ∀ k < T*width d, Cycle (R*width d) (f k))
    (agree : ∀ p ∈ interior m (R*width d), ∀ k, X k p = A k p) :
    Earns σ T (side m*R) d X (extendFee m (R*width d) f) := by
  intro j y
  by_cases hy : pos σ j y ∈ interior m (R*width d)
  · obtain ⟨v,hv,p,hp,e⟩ := mem_core.mp hy
    have h : (level j y,p) ∈ box (T*width d) (R*width d) :=
      mem_product.mpr ⟨mem_range.mpr (level_lt j y),hp⟩
    rw [← image_place σ] at h
    obtain ⟨⟨i,x⟩,_,eq⟩ := mem_image.mp h
    simp only [place,Prod.mk.injEq] at eq
    obtain ⟨i',t⟩ := repeat_tile (d := d) σ i hv
    have hit : (i',x) = (j,y) := by
      apply place_inj σ
      rw [place,place,(t x).1,(t x).2,eq.1,eq.2,e]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
    rw [extendFee,ite_eq_left hy,(t x).1,(t x).2,per _ (level_lt i x) v]
    rcases earn i x with le|⟨w,hw,q,δ,hq,bq,gap,near,le⟩
    · exact Or.inl le
    refine Or.inr ⟨w,hw,q,δ,hq,bq,gap,?_,le⟩
    intro z b k
    have h := mem_core.mpr ⟨v,hv,_,pos_mem σ i z,rfl⟩
    rw [(t z).1,(t z).2,agree _ h,a.cycle _ v]
    exact near z b k
  left
  rw [extendFee,ite_eq_right hy,sub_self]

theorem Trial.recover (a : Trial σ (T*width d) (R*width d) A) (hr : 0 < R) (ht : 0 < T)
    (earn : Earns σ T R d A f) (per : ∀ k < T*width d, Cycle (R*width d) (f k))
    {g : Raw → ℝ} (hg : Cycle (R*width d) g) {G : ℝ} (bg : ∀ p, |g p| ≤ G) :
    ∀ᶠ m in atTop, ∃ X, Supported σ (T*width d) (side m*R*width d) X ∧
      Earns σ T (side m*R) d X (extendFee m (R*width d) f) ∧
      count m * score (T*width d) (R*width d) g A f - loss m (R*width d) (T*width d) G ≤
        score (T*width d) (side m*R*width d) g X (extendFee m (R*width d) f) := by
  filter_upwards [a.cut_exists (Nat.mul_pos hr (Nat.succ_pos _))] with m h
  obtain ⟨X,ok,agree⟩ := h
  rw [Nat.mul_assoc]
  refine ⟨X,ok,earn.repeat a per agree,lower_square (Nat.mul_pos ht (Nat.succ_pos _)) hg bg
    (a.cycle 0) per ok.valid (fun p hp => agree p hp 0) ?_ ?_⟩
  · exact fun p h _ _ => ite_eq_left h
  · exact fun p h _ _ => ite_eq_right (mem_sdiff.mp h).2

end
end IceEntropy.Prism
