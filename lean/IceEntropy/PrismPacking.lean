module

public import IceEntropy.PrismFrame

/-! Every aligned initial sign sequence provides a packing to which
the uniform upper and lower surface bounds apply. -/

@[expose] public section
namespace IceEntropy.Prism
open Grid3 OpenRouting OpenSheets Layers FiniteRigidity Finset
open GridIce (diamond)
noncomputable section

variable {n u d R T : ℕ} {σ : ℕ → Bool} {l : Fin (u+1) → Offsets (Side n)}

theorem across_tile (reg : Regular σ d) (i : Index T R) (x y : Tile d) (j : Fin 3)
    (e : GridIce.dst diamond j.castSucc x.val = y.val) :
    level i y = level i x ∧ pos σ i y = pos σ i x + hop (σ (level i x)) j := by
  rw [reg.level i x]
  unfold pos level
  rw [← e]
  fin_cases j <;> simp [GridIce.dst,diamond,GridIce.off,e1,e2,hop,mul_add,add_assoc]

theorem above_tile (σ : ℕ → Bool) (i : Index T R) (x y : Tile d)
    (e : GridIce.dst diamond 3 x.val = y.val) :
    level i y = level i x + 1 ∧ pos σ i y = pos σ i x := by
  have a := level_eq i x
  have b := level_eq i y
  unfold pos
  rw [← e] at b ⊢
  simp [GridIce.dst,GridIce.off,e3] at b ⊢
  omega

def link := finRotate 4

@[simp] theorem link_h (j : Fin 3) : link j.castSucc = j.succ := by fin_cases j <;> rfl
@[simp] theorem link_v : link 3 = 0 := rfl

namespace Frame
variable (h : Frame σ (T*width d) (R*width d) l) (reg : Regular σ d)

def pack : Packing d (Index T R) (graph l) (seam u n (R*width d)) where
  loc := ⟨fun a => site n u (level a.1 a.2) (pos σ a.1 a.2),
    fun a b e => place_inj σ (site_inj h.room h.depth (place_mem σ a) (place_mem σ b) e)⟩
  port := link
  bond := by
    intro i x y k e
    change (site n u (level i x) (pos σ i x),link k) ∈ _ ∧
      graph l (site n u (level i x) (pos σ i x),link k) =
      (site n u (level i y) (pos σ i y),link k)
    cases k using Fin.lastCases with
    | last =>
      obtain ⟨a,b⟩ := above_tile σ i x y e
      rw [a,b]
      exact h.vert (level_lt i x) _
    | cast j =>
      obtain ⟨a,b⟩ := across_tile reg i x y j e
      rw [a,b,link_h]
      exact h.horiz (level_lt i x) _ _

theorem inside {k : ℕ} {p : Raw} (hk : k < T*width d) (hp : p ∈ square (R*width d)) :
    (h.pack reg).Inside (site n u k p) := by
  have q : (k,p) ∈ box (T*width d) (R*width d) := mem_product.mpr ⟨mem_range.mpr hk,hp⟩
  rw [← image_place σ] at q
  obtain ⟨a,_,e⟩ := mem_image.mp q
  exact ⟨a,congrArg (fun z : ℕ × Raw => site n u z.1 z.2) e⟩

theorem covers (ht : 0 < T) : ∀ z ∈ stubs u n (R*width d), (h.pack reg).Inside z.1.1 := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [patch_eq] at hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have e := h.inside reg (Nat.mul_pos ht (Nat.succ_pos _)) hq
  rw [site,layer_zero] at e
  exact e

end Frame
end
end IceEntropy.Prism
