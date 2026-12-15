module

public import IceEntropy.FastAttach
public import IceEntropy.FastDepth

/-! Uniform sealing at the selected mean and force. Both the prescribed bottom trace and its penalty are preserved exactly. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem pad (v : Scalar σ t B V) (top : ∀ x, V.b t x = B) (a : Interior B g h) (l : t ≤ m) :
    ∃ W, Scalar σ m B W ∧ (∀ x, W.b m x = B) ∧ W.b 0 = V.b 0 ∧
      excess W σ m B g = excess V σ t B g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  have y := a.trial N (rest σ t) n
  refine ⟨_,concatenate v y.scalar top,fun x => (join_b (V := flat N (rest σ t) B g)
    top n x).trans (y.top x),?_,?_⟩
  · simp [Mesh.join]
  rw [join_cost,excess,excess,flat_cost,sub_self,add_zero]

def CanSeal (N H : ℕ) [NeZero N] (g D ε : ℝ) :=
  ∀ {V : Flow (ZMod N)} {B h : ℝ}, Interior B g h → Scalar up (H*N) B V →
    excess V up (H*N) B g ≤ D →
    ∃ W, Scalar up (H*N) B W ∧ (∀ x, W.b (H*N) x = B) ∧ W.b 0 = V.b 0 ∧
      excess W up (H*N) B g ≤ excess V up (H*N) B g + ε

theorem sealing (sg : Stable g) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ H in atTop, ∀ᶠ N in atTop, ∀ [NeZero N], CanSeal N H g D ε := by
  obtain ⟨u,p,h⟩ := short_return g he
  filter_upwards [room_to_return sg D p] with H l
  filter_upwards [h] with N c
  intro inst V B j a v b
  have hb : |B| < 1/2 := a.margin.trans_lt (sub_lt_self _ a.pos)
  obtain ⟨i,y,o⟩ := l hb v b
  have iy : i ≤ H*N := by omega
  obtain ⟨m,mn,P,d,s,t,q⟩ := c a (v.free.bound iy) (v.mass iy) o
  have z : Scalar (rest up i) m B P := d
  have e (x) : V.b i x = P.b 0 x := congrFun s.symm x
  have r := concatenate (cut v iy) z e
  have w (x) : (Mesh.join V i P).b (i+m) x = B := (join_b e m x).trans (t x)
  obtain ⟨W,f,g',o',p'⟩ := pad r w a (show i+m ≤ H*N by omega)
  refine ⟨W,f,g',o'.trans (by simp [Mesh.join]),?_⟩
  rw [p',join_cost]
  exact add_le_add (excess_cut v iy g) q

end
end IceEntropy.Fast
