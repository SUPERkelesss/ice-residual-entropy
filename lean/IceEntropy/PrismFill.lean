module

public import IceEntropy.PrismRows

/-! Recover the fractional bond fields from global rows supported
in the test prism. Only the unknown exterior is set to its central
value, so the bottom field remains available for a reward. -/

@[expose] public section
namespace IceEntropy.Prism
open Grid3 OpenRouting OpenSheets Layers FiniteRigidity Finset SurfaceBlocks
open GridIce (diamond Bond)
open OpenRouting.Packing (wire)
noncomputable section
variable {n u d R T : ℕ} {σ : ℕ → Bool} {l : Fin (u+1) → Offsets (Side n)}
  {A : Rows}

def fill (σ : ℕ → Bool) (A : Rows) : Fields d (Index T R) := fun i e =>
  if h : e.val.1 ∈ cube 0 d then
    A (level i ⟨_,h⟩) (pos σ i ⟨_,h⟩) false e.val.2
  else if g : GridIce.dst diamond e.val.2 e.val.1 ∈ cube 0 d then
    A (level i ⟨_,g⟩) (pos σ i ⟨_,g⟩) true e.val.2
  else 1/2

namespace Supported
variable (a : Supported σ (T*width d) (R*width d) A) (reg : Regular σ d)

include a reg in
theorem match_tile (i : Index T R) (x y : Tile d) (j : Fin 4)
    (e : GridIce.dst diamond j x.val = y.val) :
    A (level i x) (pos σ i x) false j = A (level i y) (pos σ i y) true j := by
  cases j using Fin.lastCases with
  | last =>
    obtain ⟨r,t⟩ := above_tile σ i x y e
    rw [r,t]
    exact a.ver _ _
  | cast k =>
    obtain ⟨r,t⟩ := across_tile reg i x y k e
    rw [r,t]
    exact a.hor _ _ _

include a reg in
theorem fill_at (i : Index T R) (x : Tile d) (b : Bool) (j : Fin 4) :
    fill σ A i (wire x b j) = A (level i x) (pos σ i x) b j := by
  cases b
  · exact dite_eq_left x.property
  by_cases h : GridIce.src diamond j x.val ∈ cube 0 d
  · exact (dite_eq_left h).trans (a.match_tile reg i ⟨_,h⟩ x j (GridIce.dst_src _ _ _))
  have h' : GridIce.dst diamond j (GridIce.src diamond j x.val) ∈ cube 0 d := by
    rw [GridIce.dst_src]; exact x.property
  have eq : (⟨_,h'⟩ : Tile d) = x := Subtype.ext (GridIce.dst_src _ _ _)
  simp only [fill,wire,ite_true,GridIce.toCell,dite_eq_right h,dite_eq_left h',eq]

include a reg in
theorem feasible : Feasible (fill σ A : Fields d (Index T R)) := by
  intro i
  rw [feasible_rows]
  intro x b
  simp_rw [a.fill_at reg]
  exact a.ok _ _ _

variable (h : Frame σ (T*width d) (R*width d) l)

include a in
theorem retrieve (k : ℕ) (p : Raw) (m : (k,p) ∈ box (T*width d) (R*width d)) (b j) :
    (h.pack reg).current (fill σ A) ((site n u k p,b),link j) = A k p b j - 1/2 := by
  rw [← image_place σ] at m
  obtain ⟨⟨i,x⟩,_,e⟩ := mem_image.mp m
  simp only [place,Prod.mk.injEq] at e
  rw [← e.1,← e.2]
  exact eq_sub_of_add_eq ((h.read_at reg (fill σ A) i x b j).trans (a.fill_at reg i x b j))

include a in
theorem locate {v : Site u (Side n)} {b : Bool} {j : Fin 4}
    (nz : (h.pack reg).current (fill σ A) ((v,b),link j) ≠ 0) :
    ∃ k p, (k,p) ∈ box (T*width d) (R*width d) ∧ v = site n u k p ∧ A k p b j ≠ 1/2 := by
  have ins : (h.pack reg).Inside v := by
    by_contra out
    exact nz (by rw [Packing.current,(h.pack reg).coord_out _ out,LinearMap.zero_apply])
  obtain ⟨⟨i,x⟩,rfl⟩ := ins
  have m := place_mem σ (i,x)
  refine ⟨_,_,m,rfl,fun e => nz ?_⟩
  exact (a.retrieve reg h _ _ m b j).trans (sub_eq_zero.mpr e)

include a in
theorem supported_at {k : ℕ} {p : Raw} {b j} (v : A k p b j ≠ 1/2) :
    (k,p) ∈ box (T*width d) (R*width d) :=
  Classical.byContradiction fun z => v (a.outside k p z b j)

end Supported
end
end IceEntropy.Prism
