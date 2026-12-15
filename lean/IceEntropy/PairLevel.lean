module

public import IceEntropy.PairBoard
public import IceEntropy.PairSplit

@[expose] public section
namespace IceEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def Pair.level (z : Pair) : Double := fun e => mixed (z.x e) (z.y e)

def Balanced (σ : Stack) (D : Finset Cell) (q : Double) : Prop :=
  (∀ v ∈ nodes D, ∑ i, (row σ q v i).val = 4) ∧ ∀ e ∉ edges σ D, q e = 0

def load (q : Double) (e : Wire) : ℝ := (q e).val

theorem level_load (z : Pair) : load z.level = flow z.x + flow z.y := by
  funext e
  simp only [load,Pair.level,mixed,flow,Pi.add_apply,Nat.cast_add]

theorem balanced_iff (σ : Stack) (D : Finset Cell) (q : Double) :
    Balanced σ D q ↔ Law σ D 4 (load q) ∧ ∀ e ∉ edges σ D, q e = 0 := by
  have h (v : Node) : (∑ i, (row σ q v i).val) = 4 ↔
      ∑ i, load q (socket σ v i) = 4 := by
    simp only [load,row,Function.comp_apply]
    norm_cast
  unfold Balanced
  refine and_congr_left' ?_
  constructor
  · intro g x hx
    exact ⟨(h (x,false)).mp (g _ ((mem_nodes D _).mpr hx)),
      (h (x,true)).mp (g _ ((mem_nodes D _).mpr hx))⟩
  rintro g ⟨x,_|_⟩ hx
  · exact (h (x,false)).mpr (g _ ((mem_nodes D _).mp hx)).1
  · exact (h (x,true)).mpr (g _ ((mem_nodes D _).mp hx)).2

theorem Good.balanced (σ : Stack) (D : Finset Cell) {z : Pair} (h : Good σ D z) :
    Balanced σ D z.level := by
  constructor
  · intro v hv
    change (∑ i, ((row σ z.x v i).toNat + (row σ z.y v i).toNat)) = 4
    rw [sum_add_distrib]
    exact congrArg₂ Nat.add (h.first.1 v hv) (h.second.1 v hv)
  · intro e he
    rw [Pair.level,h.first.2 _ he,h.second.2 _ he]
    rfl

end
end IceEntropy.PairGraph
