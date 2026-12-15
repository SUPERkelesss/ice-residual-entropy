module

public import IceEntropy.PrismCostLimit

/-! Periodic finite-depth comparison. The upper test is an exact
fractional flow on one raw torus. It works against all the strict
periodic trials on the other stack simultaneously. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology SurfaceBlocks OpenRouting ThermodynamicLimit
open PairGraph (Tilt)
noncomputable section

variable {m d R T : ℕ} {ε G : ℝ} {σ τ : ℕ → Bool} {g : Raw → ℝ}

private theorem square_fields (he : sIh ≤ sIc) (ht : 0 < T) (hr : 0 < R)
    (hd : 0 < d) (good : GoodSize d ε) (hs : Regular σ d) (htau : Regular τ d)
    (hp : σ 0 = true ∨ τ 0 = true) (hg : Cycle (R*width d) g) (bg : ∀ p, |g p| ≤ G)
    (m : ℕ) (hm : 0 < m) :
    ∃ A B, Valid σ (T*width d) (side m*(R*width d)) A ∧ Averaged σ T (side m*R) d A B ∧
      ∀ {X f}, Supported τ (T*width d) (side m*R*width d) X → Earns τ T (side m*R) d X f →
        ∀ z, count m*z - loss m (R*width d) (T*width d) G ≤
          score (T*width d) (side m*R*width d) g X f →
        z ≤ score (T*width d) (R*width d) g (foldRows (R*width d) m A)
          (penalty (foldMeans (R*width d) m B)) +
            overhead m (R*width d) (T*width d) G (rimFrac d+ε) := by
  have hsm : 0 < side m := by unfold side span; omega
  obtain ⟨A,B,ok,avg,c⟩ := compare he ht (Nat.mul_pos hsm hr) hd good hs htau hp g zero_lt_one
  have old := ok
  rw [Nat.mul_assoc] at ok
  refine ⟨A,B,ok,avg,?_⟩
  intro X f hX hf z h
  have u := (h.trans (c hX hf))
  rw [Nat.mul_assoc (side m) R] at u
  have s := upper_square (B := B) (Nat.mul_pos ht (Nat.succ_pos _)) hm hg bg ok
    (fun k hk p hx => avg.mem old hk (by rw [Nat.mul_assoc]; exact hx))
  exact pass_cost hm (u.trans (add_le_add_left (add_le_add_left s _) _))

theorem periodic (he : sIh ≤ sIc) (ht : 0 < T) (hr : 0 < R)
    (hd : 0 < d) (good : GoodSize d ε) (hs : Regular σ d) (htau : Regular τ d)
    (hp : σ 0 = true ∨ τ 0 = true) (hg : Cycle (R*width d) g) (bg : ∀ p, |g p| ≤ G) :
    ∃ A B, Torus σ (T*width d) (R*width d) A ∧ Averaged σ T R d A B ∧
      ∀ {X f}, Trial τ (T*width d) (R*width d) X → Earns τ T R d X f →
      (∀ k < T*width d, Cycle (R*width d) (f k)) →
        score (T*width d) (R*width d) g X f ≤
          score (T*width d) (R*width d) g A (penalty B) +
            2*volume (T*width d) (R*width d)*(rimFrac d+ε) := by
  choose! X Y cases using square_fields he ht hr hd good hs htau hp hg bg
  have pos := eventually_gt_atTop (0:ℕ)
  obtain ⟨A,N,ok,mono,lim⟩ := extract (X := X) (Nat.mul_pos hr (Nat.succ_pos _))
    (pos.mono (fun m hm => (cases m hm).1))
  obtain ⟨B,avg⟩ := has_average σ T R d A
  let U := fun i => foldRows (R*width d) (N i) (X (N i))
  let V := fun i => foldMeans (R*width d) (N i) (Y (N i))
  have nn := mono.tendsto_atTop.eventually pos
  have p := reward_limit (X := U) (Nat.mul_pos ht (Nat.succ_pos _)) lim (R*width d) g
  have q := avg.limit (X := U) (Y := V) (ok.valid _)
    (nn.mono (fun i h => (cases _ h).1.folded h))
    (nn.mono (fun i h => (cases _ h).2.1.folded)) lim
  have b := (overhead_limit (R*width d) (T*width d) G (rimFrac d+ε)).comp mono.tendsto_atTop
  refine ⟨A,B,ok,avg,?_⟩
  intro Z f a earn per
  apply ge_of_tendsto ((p.sub q).add b)
  filter_upwards [nn,mono.tendsto_atTop.eventually (a.recover hr ht earn per hg bg)] with i hi h
  obtain ⟨Z',z,r,l⟩ := h
  exact (cases _ hi).2.2 z r _ l

end
end IceEntropy.Prism
