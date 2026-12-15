module

public import IceEntropy.PrismPacking

/-! Real-valued port rows in raw coordinates. This interface keeps
the incoming and outgoing face values separate at a free boundary. -/

@[expose] public section
namespace IceEntropy.Prism
open Grid3 OpenRouting OpenSheets Layers FiniteRigidity Finset SurfaceBlocks
open GridIce (diamond Bond restrictFlow)
open PairGraph (domain Tilt FeasibleBlock feasible_iff)
open OpenRouting.Packing (wire)
noncomputable section

abbrev Rows := ℕ → Raw → Bool → Tilt

def bottom (A : Rows) (p : Raw) := A 0 p true 3 - 1/2

structure Valid (σ : ℕ → Bool) (H W : ℕ) (A : Rows) : Prop where
  ok : ∀ k < H, ∀ p ∈ square W, ∀ b, A k p b ∈ domain
  hor : ∀ k < H, ∀ p ∈ square W, ∀ j : Fin 3, p+hop (σ k) j ∈ square W →
    A k p false j.castSucc = A k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k, k+1 < H → ∀ p ∈ square W, A k p false 3 = A (k+1) p true 3

structure Supported (σ : ℕ → Bool) (H W : ℕ) (A : Rows) : Prop where
  ok : ∀ k p b, A k p b ∈ domain
  hor : ∀ k p (j : Fin 3), A k p false j.castSucc = A k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k p, A k p false 3 = A (k+1) p true 3
  outside : ∀ k p, (k,p) ∉ box H W → ∀ b j, A k p b j = 1/2

variable {n u d R T : ℕ} {σ : ℕ → Bool} {l : Fin (u+1) → Offsets (Side n)}

theorem endpoint (e : Bond diamond (cube 0 d)) :
    ∃ x : Tile d, ∃ s : Bool, wire x s e.val.2 = e := by
  rcases (GridIce.mem_edges _ _ _).mp e.property with a|a
  · exact ⟨⟨_,a⟩,false,rfl⟩
  refine ⟨⟨_,a⟩,true,Subtype.ext ?_⟩
  change (GridIce.src diamond e.val.2 (GridIce.dst diamond e.val.2 e.val.1),e.val.2) = e.val
  rw [GridIce.src_dst]

theorem feasible_rows (F : Field d) :
    FeasibleBlock F ↔ ∀ x : Tile d, ∀ b, (fun j => F (wire x b j)) ∈ domain := by
  let G := fun e : GridIce.Wire => if h : e ∈ GridIce.edges diamond (cube 0 d) then F ⟨e,h⟩ else 0
  have e : restrictFlow diamond (cube 0 d) G = F := by
    funext a; simp only [restrictFlow,G,dite_eq_left a.property]
  rw [← e,feasible_iff]
  constructor
  · intro h x b
    refine ⟨fun j => h.1 _ (wire x b j).property,?_⟩
    cases b
    · exact (h.2 x.val x.property).1
    · exact (h.2 x.val x.property).2
  intro h
  constructor
  · intro a ha
    obtain ⟨x,b,q⟩ := endpoint (d := d) ⟨a,ha⟩
    have k := (h x b).1 a.2
    dsimp only at k
    rw [show wire x b a.2 = ⟨a,ha⟩ from q] at k
    exact k
  exact fun a ha => ⟨(h ⟨a,ha⟩ false).2,(h ⟨a,ha⟩ true).2⟩

namespace Frame
variable (h : Frame σ (T*width d) (R*width d) l) (reg : Regular σ d)
  (F : Fields d (Index T R))

def read : Rows := fun k p b j =>
  (h.pack reg).current F ((site n u k p,b),link j) + 1/2

theorem read_at (i : Index T R) (x : Tile d) (b : Bool) (j : Fin 4) :
    h.read reg F (level i x) (pos σ i x) b j = F i (wire x b j) := by
  let P := h.pack reg
  change P.coord ((P.loc (i,x),b),P.port j) (F-half d _) + 1/2 = _
  rw [P.coord_in]
  exact sub_add_cancel _ _

theorem valid (hf : Feasible F) (hj : (h.pack reg).Joined F) :
    Valid σ (T*width d) (R*width d) (h.read reg F) := by
  constructor
  · intro k hk p hp b
    have s : (k,p) ∈ box (T*width d) (R*width d) := mem_product.mpr ⟨mem_range.mpr hk,hp⟩
    rw [← image_place σ] at s
    obtain ⟨⟨i,x⟩,_,q⟩ := mem_image.mp s
    simp only [place,Prod.mk.injEq] at q
    rw [← q.1,← q.2,show h.read reg F (level i x) (pos σ i x) b =
      fun j => F i (wire x b j) from funext (h.read_at reg F i x b)]
    exact (feasible_rows _).mp (hf i) x b
  · intro k hk p hp j hq
    obtain ⟨e,r⟩ := h.horiz hk p j
    have eq := hj _ e (h.inside reg hk hp) (by rw [r]; exact h.inside reg hk hq)
    rw [r] at eq
    rw [read,read,link_h]
    exact congrArg (· + 1/2) eq
  intro k hk p hp
  obtain ⟨e,r⟩ := h.vert (Nat.lt_of_succ_lt hk) p
  have eq := hj _ e (h.inside reg (Nat.lt_of_succ_lt hk) hp)
    (by rw [r]; exact h.inside reg hk hp)
  rw [r] at eq
  exact congrArg (· + 1/2) eq

theorem read_reward (g : Side n → ℝ) :
    (∑ z ∈ stubs u n (R*width d), lift u g z * (h.pack reg).current F z) =
      ∑ p ∈ square (R*width d), g (reduce n p) * bottom (h.read reg F) p := by
  rw [stubs,sum_image foot_inj.injOn,patch_eq,sum_image (reduce_inj h.room)]
  refine sum_congr rfl fun p _ => ?_
  rw [bottom,read,add_sub_cancel_right,site,layer_zero]
  rfl

end Frame
end
end IceEntropy.Prism
