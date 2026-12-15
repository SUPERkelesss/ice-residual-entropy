module

public import IceEntropy.MeshShort

/-! Isotropic comparison. Every sealed flow can be tested, with no
strictness or smoothness assumptions. The top of the bounding flow
is still free. -/

@[expose] public section
namespace IceEntropy.Mesh
open Prism ThermodynamicLimit SurfaceBlocks OpenRouting
open PairGraph (bulkP)
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {σ τ : ℕ → Bool}
  {T R d : ℕ} {g K : G → ℝ} {ε M L δ β r : ℝ}

def error (T d : ℕ) (ε r M δ L : ℝ) :=
  (width d:ℝ)*(2*T*(rimFrac d+ε) + 4*r*(M+T*bulkP 0) + 2*δ + L)

theorem uniform (he : sIh ≤ sIc) (ht : 0 < T) (hr : 0 < R)
    (hd : 0 < d) (good : GoodSize d ε) (c : Chart x y (R*width d))
    (sign : σ 0 = true ∨ τ 0 = true)
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 100*width d*β ≤ r*r) :
    ∃ U : Flow G, Free x y 1 (stretch d σ) (T*width d) U ∧
      ∀ V : Flow G, Sealed x y 1 (stretch d τ) (T*width d) V →
      V.value (stretch d τ) (T*width d) (magnify d g) ≤
        U.value (stretch d σ) (T*width d) (magnify d g) + error T d ε r M δ L := by
  have b := mul_le_of_le_one_right rr.le rr'
  obtain ⟨W,w,sm,q⟩ := compare he ht hr hd good c sign bg hg ker app rr rr'
    (by linarith only [small,b,rr])
  obtain ⟨U,u,le⟩ := w.expand sm bg rr rr' (by linarith only [small,b,rr])
  refine ⟨U,u,?_⟩
  intro V v
  obtain ⟨Z,z,t,m,l⟩ := compress_lower v ker app bg rr rr'
    (by linarith only [small,b,rr])
  have a := q Z β (r/2) r z t m (half_pos rr) rr rr'
    (by linarith only [small,mul_pos rr rr]) (by linarith only [small,b,rr])
  unfold error
  linarith only [l,le,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (width d) (α := ℝ))]

end
end IceEntropy.Mesh
