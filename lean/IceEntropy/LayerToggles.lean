module

public import IceEntropy.Layers
public import IceEntropy.GeneralSlab

/-!
Local colour changes on both sublattices of an ice sheet. The only
geometric conditions are evenness at every vertex and support in a
footprint. The row indicator can be taken in either order.
-/

@[expose] public section
namespace IceEntropy.LayerToggles
open ColorVertex Layers TileAction Finset
noncomputable section
variable {Q ι : Type*}

def change (m u : Mask Q) : Mask Q := fun p => if m p then !(u p) else u p

@[simp] theorem change_twice (m u : Mask Q) : change m (change m u) = u := by
  funext p
  by_cases h : m p <;> simp [change, h]

def inner (b : Labels Q) : Equiv.Perm (Labels Q) where
  toFun a p := change (b p) (a p)
  invFun a p := change (b p) (a p)
  left_inv a := funext fun p => change_twice (b p) (a p)
  right_inv a := funext fun p => change_twice (b p) (a p)

def state (d : Offsets Q) (u v : Mask Q) (a : Labels Q) (q : Bool × Q) : Ports :=
  if q.1 then bundle u (cross d a) q.2 else bundle v a q.2

def legs (d : Offsets Q) (m : Mask Q) (b : Labels Q) (q : Bool × Q) :=
  univ.filter (fun i => state d m (fun _ => false) b q i = true)

theorem updated (d : Offsets Q) (m u v : Mask Q) (b a : Labels Q) (q : Bool × Q) :
    state d (change m u) v (inner b a) q =
      flip (legs d m b q) (state d u v a q) := by
  funext j
  rcases q with ⟨side,p⟩
  cases j using Fin.cases <;> cases side <;>
    simp [state,legs,ColorVertex.flip,inner,change,cross]

variable [Fintype Q]

theorem factored (d : Offsets Q) (u v : Mask Q) (a : Labels Q) :
    localWeight w d u v a = ∏ q, w (state d u v a q) := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp [state,localWeight,ClosedIce.weight,mul_comm]

theorem nonnegative (d : Offsets Q) (u v : Mask Q) (a : Labels Q) :
    0 ≤ localWeight w d u v a := by
  rw [factored]
  exact prod_nonneg fun q _ => Nat.cast_nonneg _

structure Window (d : Offsets Q) where
  T : Finset Q
  m : Mask Q
  b : Labels Q
  even : ∀ q, Even (legs d m b q).card
  outside : ∀ q, q.2 ∉ T → legs d m b q = ∅

namespace Window
variable {d : Offsets Q} (A : Window d)

def W := (univ : Finset Bool) ×ˢ A.T

omit [Fintype Q] in
theorem card_W : A.W.card = 2 * A.T.card := by simp [W]

omit [Fintype Q] in
theorem off_mask (p : Q) (hp : p ∉ A.T) : A.m p = false := by
  have h : (0 : Fin 4) ∉ legs d A.m A.b (true,p) := by
    rw [A.outside _ hp]; simp
  simpa [legs,state] using h

omit [Fintype Q] in
theorem fixed (q : Bool × Q) (hq : q.2 ∉ A.T) (u v : Mask Q) (a : Labels Q) :
    state d (change A.m u) v (inner A.b a) q = state d u v a q := by
  rw [updated, A.outside q hq]
  funext i
  simp [ColorVertex.flip]

def factor (u v : Mask Q) (a : Labels Q) :=
  ∏ q ∈ A.W, ratio (legs d A.m A.b q) (state d u v a q)

theorem factor_eq (u v : Mask Q) (a : Labels Q) :
    0 < A.factor u v a ∧ A.factor u v a ≤ 3 ^ (2*A.T.card) ∧
    localWeight w d (change A.m u) v (inner A.b a) =
      localWeight w d u v a * A.factor u v a := by
  rw [← A.card_W, factored, factored]
  simp_rw [updated]
  apply prod_ratio A.W (state d u v a) _ A.even
  intro q h
  rw [A.outside q (by simpa [W] using h), ratio_empty]

def blank (u : Mask Q) : Prop := ∀ p ∈ A.T, u p = false

def event (back : Bool) (u : Mask Q) : Prop :=
  A.blank (if back then change A.m u else u)

open Classical in
def bit (back : Bool) (u : Mask Q) : ℝ := if A.event back u then 1 else 0

def toggle (back : Bool) : Toggle (Mask Q) where
  flip := change A.m
  sign u := A.bit back u - A.bit back (change A.m u)
  inv := change_twice A.m
  neg u := by rw [change_twice, neg_sub]
  values u := by
    unfold bit
    split_ifs <;> norm_num

def score (back : Bool) (u v : Mask Q) (a : Labels Q) :=
  (A.toggle back).sign u * A.factor u v a

theorem bounded (back : Bool) (u v : Mask Q) (a : Labels Q) :
    |A.score back u v a| ≤ 3 ^ (2*A.T.card) := by
  obtain ⟨hp, hb, _⟩ := A.factor_eq u v a
  rw [score, abs_mul, abs_of_pos hp]
  rcases (A.toggle back).values u with h|h|h <;> simp [h,hb,hp.trans_le hb |>.le]

theorem term (back : Bool) (u v : Mask Q) (a : Labels Q) :
    (A.toggle back).sign u * localWeight w d (change A.m u) v (inner A.b a) =
      localWeight w d u v a * A.score back u v a := by
  rw [(A.factor_eq u v a).2.2, score, mul_left_comm]

omit [Fintype Q] in
theorem other (B : Window d) (h : Disjoint A.T B.T) (back : Bool)
    (u v : Mask Q) (a : Labels Q) :
    B.score back (change A.m u) v (inner A.b a) = B.score back u v a := by
  have out (p : Q) (hp : p ∈ B.T) : p ∉ A.T :=
    fun ha => disjoint_left.mp h ha hp
  have hm (z : Mask Q) (p : Q) (hp : p ∈ B.T) : change A.m z p = z p := by
    simp [change,A.off_mask p (out p hp)]
  have bt (x y : Mask Q) (hxy : ∀ p ∈ B.T, x p = y p) : B.bit back x = B.bit back y := by
    have e : B.event back x ↔ B.event back y := by
      unfold event blank
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      cases back <;> simp [change,hxy p hp]
    by_cases hx : B.event back x
    · simp [bit, hx, e.mp hx]
    · simp [bit, hx, e.not.mp hx]
  have eq : (B.toggle back).sign (change A.m u) = (B.toggle back).sign u := by
    change B.bit back (change A.m u) - B.bit back (change B.m (change A.m u)) =
      B.bit back u - B.bit back (change B.m u)
    rw [bt _ u (hm u),bt (change B.m (change A.m u)) (change B.m u) (by
      intro p hp
      simp only [change, A.off_mask p (out p hp), Bool.false_eq_true, ite_false])]
  rw [score, score, eq]
  congr 1
  apply prod_congr rfl
  intro q hq
  rw [A.fixed q (out q.2 (mem_product.mp hq).2)]

variable [DecidableEq Q]

open Classical in
theorem cut (back : Bool) (X : Matrix (Mask Q) (Mask Q) ℝ) :
    ((A.toggle back).op * X).trace =
      (∑ u, if A.event back u then X (change A.m u) u else 0) -
      (∑ u, if A.event back u then X u (change A.m u) else 0) :=
  LocalTrace.cut_difference (A.toggle back) (A.event back) (fun _ => rfl) X

end Window

variable [DecidableEq Q] {d : Offsets Q}

def switches (A : ι → Window d) (h : Pairwise fun i j => Disjoint (A i).T (A j).T)
    (back : Bool) : Local (localWeight w d)
      (fun i => (A i).toggle back) (fun i => (A i).score back) where
  perm i _ _ := inner (A i).b
  term i := (A i).term back
  disjoint i j hij := (A i).other (A j) (h hij) back

end
end IceEntropy.LayerToggles
