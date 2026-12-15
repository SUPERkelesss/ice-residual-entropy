module

public import IceEntropy.MeshLaw

/-! Approximating a single log moment. This does not need an
entropy comparison or a special first sign. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism Filter Topology SurfaceBlocks OpenRouting
open PairGraph (domain Tilt bulkP)
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {σ : ℕ → Bool}
  {T R d : ℕ} {g K : G → ℝ} {ε M L δ β r η u : ℝ}

def allowance (T d : ℕ) (ε r M δ L : ℝ) :=
  (width d:ℝ)*(T*(rimFrac d+ε) + 2*r*(M+T*bulkP 0) + δ + L)

theorem law_free (σ : ℕ → Bool) (ht : 0 < T) (hr : 0 < R) (hd : 0 < d)
    (good : GoodSize d ε) (c : Chart x y (R*width d))
    (bg : ∀ z, |g z| ≤ M) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 100*width d*β ≤ r*r) (hL : 0 ≤ L) (he : 0 < η) :
    ∀ᶠ m in atTop, ∃ U, Free x y 1 (stretch d σ) (T*width d) U ∧
      readLaw x y (stretch d σ) (T*width d) (R*width d) m (magnify d g) ≤
        U.value (stretch d σ) (T*width d) (magnify d g) + allowance T d ε r M δ L + η := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  filter_upwards [avg_high ht hr hd good (stretch_reg d σ) c bg (div_pos he w)] with m a
  obtain ⟨A,B,h,b,t⟩ := a
  have k := mul_le_of_le_one_right rr.le rr'
  obtain ⟨U,u,s,e⟩ := upper h b (stretch_reg d σ) c hr ht ker app bg rr rr'
    (by linarith only [k,small,rr])
  rw [bands_stretch] at u e
  obtain ⟨V,v,q⟩ := u.expand s bg rr rr' (by linarith only [k,small,rr])
  refine ⟨V,v,?_⟩
  rw [readLaw_eq,allowance]
  have t' := mul_le_mul_of_nonneg_left t w.le
  rw [mul_add (width d:ℝ) _ (η/width d),mul_div_cancel₀ _ w.ne'] at t'
  linarith only [q,t',mul_le_mul_of_nonneg_left e w.le,mul_nonneg w.le hL]

theorem law_sealed {V : Flow G} (ht : 0 < T) (hr : 0 < R) (hd : 0 < d)
    (good : GoodSize d ε) (c : Chart x y (R*width d))
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 100*width d*β ≤ r*r) (he : 0 < η)
    (v : Sealed x y 1 (stretch d σ) (T*width d) V) :
    ∀ᶠ m in atTop, V.value (stretch d σ) (T*width d) (magnify d g) ≤
      readLaw x y (stretch d σ) (T*width d) (R*width d) m (magnify d g) +
        allowance T d ε r M δ L + η := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have k := mul_le_of_le_one_right rr.le rr'
  obtain ⟨U,u,s,t,l⟩ := compress_lower v ker app bg rr rr' (by linarith only [k,small,rr])
  obtain ⟨X,f,a,e,cy,z⟩ := lower c hr ht u s t (half_pos rr) rr rr'
    (by linarith only [small,mul_pos rr rr]) (by linarith only [k,small,rr]) hg
  filter_upwards [avg_low ht hr hd good (stretch_reg d σ) c bg (div_pos he w) a e cy] with m h
  rw [readLaw_eq,allowance]
  have t' := mul_le_mul_of_nonneg_left h w.le
  rw [mul_add (width d:ℝ) _ (η/width d),mul_div_cancel₀ _ w.ne'] at t'
  linarith only [l,t',mul_le_mul_of_nonneg_left z w.le]

theorem law_price (σ : ℕ → Bool) (ht : 0 < T) (hr : 0 < R) (hd : 0 < d)
    (good : GoodSize d ε) (c : Chart x y (R*width d))
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 100*width d*β ≤ r*r) (hL : 0 ≤ L) (he : 0 < η)
    (hu : 0 ≤ u) (close : ∀ U, Free x y 1 (stretch d σ) (T*width d) U →
      U.value (stretch d σ) (T*width d) (magnify d g) ≤
        price x y (stretch d σ) (T*width d) (magnify d g) + u) :
    ∀ᶠ m in atTop,
      |readLaw x y (stretch d σ) (T*width d) (R*width d) m (magnify d g) -
        price x y (stretch d σ) (T*width d) (magnify d g)| ≤ allowance T d ε r M δ L + η + u := by
  obtain ⟨V,v,b⟩ := near_price x y (stretch d σ) (T*width d) (magnify d g) (half_pos he)
  filter_upwards [law_free σ ht hr hd good c bg ker app rr rr' small hL he,
    law_sealed ht hr hd good c bg hg ker app rr rr' small (half_pos he) v] with m a e
  obtain ⟨U,h,t⟩ := a
  rw [abs_le]
  exact ⟨by linarith only [e,b,hu],by linarith only [t,close U h]⟩

end
end IceEntropy.Mesh
