module

public import IceEntropy.PrismTiles

/-! The initial layers of the actual word, on an injectively embedded
raw square. The vertical successor formula also covers the last
layer of the prism, whose successor lies in the exterior. -/

@[expose] public section
namespace IceEntropy.Prism
open OpenRouting OpenSheets Layers FiniteRigidity Finset
noncomputable section

def reduce (n : ℕ) (p : Raw) : Side n := (p.1,p.2)
def layer (u k : ℕ) : Fin (u+1) := ⟨k%(u+1),Nat.mod_lt _ (by omega)⟩
def site (n u k : ℕ) (p : Raw) : Site u (Side n) := (layer u k,reduce n p)

variable {n u W H : ℕ} {σ : ℕ → Bool} {l : Fin (u+1) → Offsets (Side n)}

theorem raw_val (hw : W ≤ n+1) {p : Raw} (hp : p ∈ square W) :
    ((↑(reduce n p).1.val : ℤ), (↑(reduce n p).2.val : ℤ)) = p := by
  have aux (a : ℤ) (ha : 0 ≤ a ∧ a < W) : (↑(a : ZMod (n+1)).val : ℤ) = a := by
    have e : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha.1).symm
    have lt : a.toNat < n+1 := by omega
    conv => lhs; rw [e,Int.cast_natCast,ZMod.val_natCast_of_lt lt]
    exact e.symm
  exact Prod.ext (aux _ (mem_square.mp hp).1) (aux _ (mem_square.mp hp).2)

theorem reduce_inj (hw : W ≤ n+1) : Set.InjOn (reduce n) (square W) := by
  intro p hp q hq e
  rw [← raw_val hw hp,← raw_val hw hq,e]

theorem patch_eq (n W : ℕ) :
    SurfaceTests.patch n W W = (square W).image (reduce n) := by
  ext p
  simp only [SurfaceTests.patch,RectangularPatch.rect,mem_image,mem_product,mem_range,mem_square]
  constructor
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩
    refine ⟨(i,j),by dsimp; omega,?_⟩
    simp [reduce]
  rintro ⟨⟨i,j⟩,h,rfl⟩
  dsimp at h
  refine ⟨(i.toNat,j.toNat),by dsimp; omega,?_⟩
  apply Prod.ext <;> simp only [reduce]
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1.1]
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h.2.1]

theorem layer_val {k : ℕ} (h : k ≤ u) : (layer u k).val = k :=
  Nat.mod_eq_of_lt (by omega)

@[simp] theorem layer_zero (u : ℕ) : layer u 0 = 0 := Fin.ext (layer_val (Nat.zero_le u))

theorem site_inj (hw : W ≤ n+1) (hh : H ≤ u) :
    Set.InjOn (fun a : ℕ × Raw => site n u a.1 a.2) (box H W) := by
  rintro ⟨k,p⟩ hp ⟨j,q⟩ hq eq
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨c,d⟩ := mem_product.mp hq
  have hk : k ≤ u := (mem_range.mp a).le.trans hh
  have hj : j ≤ u := (mem_range.mp c).le.trans hh
  have e : (layer u k).val = (layer u j).val := congrArg (fun z => z.1.val) eq
  rw [layer_val hk,layer_val hj] at e
  exact Prod.ext e (reduce_inj hw b d (congrArg Prod.snd eq))

structure Frame (σ : ℕ → Bool) (H W : ℕ) {n u : ℕ} (l : Fin (u+1) → Offsets (Side n)) : Prop where
  room : W ≤ n+1
  depth : H ≤ u
  row : ∀ k < H, ∀ (p : Raw) (j : Fin 3),
    l (layer u k) j (reduce n p) = reduce n (p + hop (σ k) j)

abbrev seam (u n W : ℕ) := wired u (SurfaceTests.patch n W W)
abbrev stubs (u n W : ℕ) := (SurfaceTests.patch n W W).image (foot u)

namespace Frame
variable (h : Frame σ H W l)

include h in
theorem horiz {k : ℕ} (hk : k < H) (p : Raw) (j : Fin 3) :
    (site n u k p,j.succ) ∈ seam u n W ∧
    graph l (site n u k p,j.succ) = (site n u k (p+hop (σ k) j),j.succ) := by
  refine ⟨horizontal _ _ _ _,?_⟩
  rw [site,site,across,h.row k hk]

include h in
theorem vert {k : ℕ} (hk : k < H) (p : Raw) :
    (site n u k p,0) ∈ seam u n W ∧
    graph l (site n u k p,0) = (site n u (k+1) p,0) := by
  let i : Fin u := ⟨k,hk.trans_le h.depth⟩
  have a : layer u k = i.castSucc := Fin.ext (layer_val (le_of_lt i.isLt))
  have b : layer u (k+1) = i.succ := Fin.ext (layer_val i.isLt)
  rw [site,site,a,b]
  exact ⟨ordinary _ _ _,successor _ _ _⟩

end Frame

def startWord (σ : ℕ → Bool) (H : ℕ) : List Bool :=
  List.ofFn (fun i : Fin H => σ i.val)

theorem frame_order {s : Bool} {v : List Bool} (hw : W ≤ n+1) (hh : H ≤ v.length)
    (init : startWord σ H <+: s::v) :
    Frame σ H W (order (SideMap n) s v) := by
  refine ⟨hw,hh,?_⟩
  intro k hk p j
  have eq : (s::v).get (layer v.length k) = σ k := by
    obtain ⟨t,ht⟩ := init
    have kt : (layer v.length k).val = k := layer_val (hk.le.trans hh)
    have hv : (layer v.length k).val < (startWord σ H).length := by
      simpa [startWord,kt] using hk
    rw [List.get_eq_getElem]
    simp only [← ht,List.getElem_append_left hv]
    simp [startWord,kt]
  unfold order
  rw [eq]
  cases σ k <;> fin_cases j <;>
    simp [SideMap,TorusGeometry.positive,TorusGeometry.step,reverse,reduce,hop,sign]
  rfl

end
end IceEntropy.Prism
