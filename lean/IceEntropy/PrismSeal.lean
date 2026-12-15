module

public import IceEntropy.PrismFill

/-! Exact agreement across all edges touching the exterior. The only
possible noncentral incoming port without a predecessor in the prism
is a free bottom stub. -/

@[expose] public section
namespace IceEntropy.Prism.Supported
open OpenRouting OpenSheets Layers FiniteRigidity Finset SurfaceBlocks
noncomputable section

variable {n u d R T : ℕ} {σ : ℕ → Bool} {l : Fin (u+1) → Offsets (Side n)}
  {A : Rows} (a : Supported σ (T*width d) (R*width d) A)
  (reg : Regular σ d) (h : Frame σ (T*width d) (R*width d) l)

include a in
private theorem send {k : ℕ} {p : Raw} {j : Fin 4} (nz : A k p false j ≠ 1/2) :
    (h.pack reg).current (fill σ A) (src (site n u k p,link j)) =
    (h.pack reg).current (fill σ A) (dst (graph l (site n u k p,link j))) := by
  have m := a.supported_at nz
  have hk := mem_range.mp (mem_product.mp m).1
  unfold src
  rw [a.retrieve reg h k p m]
  cases j using Fin.lastCases with
  | last =>
    have v := a.ver k p
    have t := a.supported_at (b := true) (j := 3) (k := k+1) (p := p) (v ▸ nz)
    rw [show link (Fin.last 3) = 0 from rfl, (h.vert hk p).2]
    exact (congrArg (· - 1/2) v).trans (a.retrieve reg h _ _ t true 3).symm
  | cast i =>
    have v := a.hor k p i
    have t := a.supported_at (b := true) (j := i.castSucc) (k := k)
      (p := p+hop (σ k) i) (v ▸ nz)
    rw [link_h,(h.horiz hk p i).2,← link_h i]
    exact (congrArg (· - 1/2) v).trans (a.retrieve reg h _ _ t true i.castSucc).symm

include a h in
private theorem incoming {k : ℕ} {p : Raw} {j : Fin 4}
    (nz : A k p true j ≠ 1/2) {z : Slot (Site u (Side n))}
    (hz : z ∈ seam u n (R*width d)) (e : graph l z = (site n u k p,link j)) :
    ∃ t q, z = (site n u t q,link j) ∧ A t q false j ≠ 1/2 := by
  cases j using Fin.lastCases with
  | last =>
    cases k with
    | zero =>
      have hp := (mem_product.mp (a.supported_at nz)).2
      have free := (exposed l (SurfaceTests.patch n (R*width d) (R*width d)) z hz).2
      rw [e,site,layer_zero] at free
      exact (free (mem_image.mpr ⟨reduce n p,by rw [patch_eq]; exact mem_image_of_mem _ hp,
        rfl⟩)).elim
    | succ k =>
      have hk := Nat.lt_of_succ_lt (mem_range.mp (mem_product.mp (a.supported_at nz)).1)
      exact ⟨k,p,(graph l).injective (e.trans (h.vert hk p).2.symm),fun y =>
        nz ((a.ver k p).symm.trans y)⟩
  | cast i =>
    let q := p-hop (σ k) i
    have eq : q+hop (σ k) i = p := sub_add_cancel _ _
    have hk := mem_range.mp (mem_product.mp (a.supported_at nz)).1
    refine ⟨k,q,(graph l).injective ?_,?_⟩
    · rw [e,link_h,(h.horiz hk q i).2,eq]
    rw [a.hor,eq]
    exact nz

include a in
theorem sealed : (h.pack reg).Sealed (fill σ A) := by
  intro z hz
  by_cases s : (h.pack reg).current (fill σ A) (src z) = 0
  · by_cases t : (h.pack reg).current (fill σ A) (dst (graph l z)) = 0
    · exact s.trans t.symm
    obtain ⟨⟨v,i⟩,e⟩ : ∃ v : Slot (Site u (Side n)), graph l z = v := ⟨_,rfl⟩
    obtain ⟨j,rfl⟩ := link.surjective i
    rw [e] at t
    obtain ⟨k,p,_,rfl,nz⟩ := a.locate reg h (v := v) (b := true) (j := j) t
    obtain ⟨k',q,rfl,nz'⟩ := a.incoming h nz hz e
    exact a.send reg h nz'
  obtain ⟨v,i⟩ := z
  obtain ⟨j,rfl⟩ := link.surjective i
  obtain ⟨_,_,_,rfl,nz⟩ := a.locate reg h (v := v) (b := false) (j := j) s
  exact a.send reg h nz

end
end IceEntropy.Prism.Supported
