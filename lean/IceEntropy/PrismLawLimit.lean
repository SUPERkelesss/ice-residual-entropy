module

public import IceEntropy.PrismLaw

/-! Every sufficiently large window can be bounded using a periodic
fractional flow. The upper estimate is simultaneous with any fixed
finite collection of recovery estimates. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology SurfaceBlocks OpenRouting
open PairGraph (Tilt)
noncomputable section

variable {T R d : ℕ} {σ : ℕ → Bool} {g : Raw → ℝ} {G ε η : ℝ}

theorem law_high (ht : 0 < T) (hr : 0 < R) (hd : 0 < d) (good : GoodSize d ε)
    (reg : Regular σ d) (hg : Cycle (R*width d) g) (bg : ∀ p, |g p| ≤ G) (he : 0 < η) :
    ∀ᶠ m in atTop, ∃ A B, Torus σ (T*width d) (R*width d) A ∧ Averaged σ T R d A B ∧
      law σ (T*width d) (R*width d) m g ≤
        score (T*width d) (R*width d) g A (penalty B) +
          volume (T*width d) (R*width d)*(rimFrac d+ε) + η := by
  by_contra hn
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose! X Y h using (fun m => law_upper ht hd good reg hg bg (m := m))
  have pos := eventually_gt_atTop (0:ℕ)
  obtain ⟨A,n,a,mono,lim⟩ := extract_sub (X := X) (Nat.mul_pos hr (Nat.succ_pos _)) hφ
    (pos.mono (fun m hm => (h m hm).1))
  obtain ⟨B,b⟩ := has_average σ T R d A
  let N := φ ∘ n
  let U := fun i => foldRows (R*width d) (N i) (X (N i))
  let V := fun i => foldMeans (R*width d) (N i) (Y (N i))
  have grow : Tendsto N atTop atTop := (hφ.comp mono).tendsto_atTop
  have nn := grow.eventually pos
  have p := reward_limit (X := U) (Nat.mul_pos ht (Nat.succ_pos _)) lim (R*width d) g
  have q := b.limit (X := U) (Y := V) (a.valid _)
    (nn.mono (fun i h₀ => (h _ h₀).1.folded h₀))
    (nn.mono (fun i h₀ => (h _ h₀).2.1.folded)) lim
  have r := ((overhead_limit (R*width d) (T*width d) G (rimFrac d+ε)).comp grow).div_const 2
  rw [show 2*volume (T*width d) (R*width d)*(rimFrac d+ε)/2 =
      volume (T*width d) (R*width d)*(rimFrac d+ε) by ring] at r
  obtain ⟨i,hi,t⟩ := (nn.and (((p.sub q).add r).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  exact w (n i) ⟨A,B,a,b,(h _ hi).2.2.trans t.le⟩

theorem law_low (ht : 0 < T) (hr : 0 < R) (hd : 0 < d) (good : GoodSize d ε)
    (reg : Regular σ d) (hg : Cycle (R*width d) g) (bg : ∀ p, |g p| ≤ G) (he : 0 < η)
    {A : Rows} {f : ℕ → Raw → ℝ} (a : Trial σ (T*width d) (R*width d) A)
    (earn : Earns σ T R d A f) (per : ∀ k < T*width d, Cycle (R*width d) (f k)) :
    ∀ᶠ m in atTop, score (T*width d) (R*width d) g A f ≤ law σ (T*width d) (R*width d) m g +
      volume (T*width d) (R*width d)*(rimFrac d+ε) + η := by
  have v := (overhead_limit (R*width d) (T*width d) G (rimFrac d+ε)).div_const 2
  filter_upwards [law_lower ht hr hd good reg hg bg a earn per,
    v.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with m b t
  linarith only [b,t]

end
end IceEntropy.Prism
