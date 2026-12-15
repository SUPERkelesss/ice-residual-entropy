module

public import IceEntropy.LayerToggles
public import Mathlib.Logic.Relation

/-! Realizing even vertical masks inside a connected finite footprint.
An auxiliary bottom and top mask allow a single edge to have two ends.
XOR cancels the intermediate ends of successive edges. -/

@[expose] public section
namespace IceEntropy.ParityPaths
open Layers LayerToggles ColorVertex Finset Relation
noncomputable section

variable {Q : Type*} {d : Offsets Q} {T : Finset Q}

def Adj (d : Offsets Q) (T : Finset Q) (p q : Q) : Prop :=
  p ∈ T ∧ q ∈ T ∧ ∃ r ∈ T, ∃ i j : Fin 3, d i r = p ∧ d j r = q

def Connected (d : Offsets Q) (T : Finset Q) : Prop :=
  ∃ o ∈ T, ∀ p ∈ T, ReflTransGen (Adj d T) o p

def EvenPorts (x : Ports) := Even (univ.filter fun i => x i = true).card

theorem xor_even (x y : Ports) (hx : EvenPorts x) (hy : EvenPorts y) :
    EvenPorts (fun i => x i ^^ y i) := by
  have h : ∀ a b : Ports, Even (univ.filter fun i => a i = true).card →
      Even (univ.filter fun i => b i = true).card →
      Even (univ.filter fun i => (a i ^^ b i) = true).card := by decide +kernel
  exact h x y hx hy

def Realizes (d : Offsets Q) (T : Finset Q) (u v : Mask Q) : Prop :=
  ∃ b : Labels Q, ∀ q, EvenPorts (state d u v b q) ∧
    (q.2 ∉ T → ∀ i, state d u v b q i = false)

def zeroMask : Mask Q := fun _ => false
def add (u v : Mask Q) : Mask Q := fun p => u p ^^ v p

theorem empty : Realizes d T zeroMask zeroMask := by
  refine ⟨fun _ _ => false, fun q => ?_⟩
  have h : state d zeroMask zeroMask (fun _ _ => false) q = fun _ => false := by
    funext i
    cases i using Fin.cases <;> simp [state,cross,zeroMask]
  rw [h]
  simp [EvenPorts]

theorem combine {u v u' v' : Mask Q} (h : Realizes d T u v) (g : Realizes d T u' v') :
    Realizes d T (add u u') (add v v') := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := g
  let a : Labels Q := fun p i => b p i ^^ c p i
  refine ⟨a, fun q => ?_⟩
  have eq : state d (add u u') (add v v') a q =
      fun i => state d u v b q i ^^ state d u' v' c q i := by
    funext i
    rcases q with ⟨s,p⟩
    cases i using Fin.cases <;> cases s <;> simp [state,cross,add,a]
  rw [eq]
  refine ⟨xor_even _ _ (hb q).1 (hc q).1, fun hq i => ?_⟩
  simp only [(hb q).2 hq i,(hc q).2 hq i,Bool.false_xor]

variable [DecidableEq Q]

def point (p : Q) : Mask Q := fun x => decide (x = p)
def spoke (r : Q) (i : Fin 3) : Labels Q := fun x j => decide (x = r) && decide (j = i)

theorem edge (r : Q) (i : Fin 3) (hr : r ∈ T) (hp : d i r ∈ T) :
    Realizes d T (point (d i r)) (point r) := by
  let ends (q : Bool × Q) := if q.1 then d i r else r
  let pattern (b : Bool) : Ports := Fin.cons b (fun j => b && decide (j = i))
  have even : ∀ j : Fin 3, ∀ b : Bool, Even (univ.filter fun k : Fin 4 =>
      (Fin.cons b (fun l => b && decide (l = j)) : Ports) k = true).card := by decide +kernel
  refine ⟨spoke r i, fun q => ?_⟩
  have eq : state d (point (d i r)) (point r) (spoke r i) q =
      pattern (decide (q.2 = ends q)) := by
    funext k
    rcases q with ⟨s,x⟩
    cases k using Fin.cases with
    | zero => cases s <;> simp [state,point,ends,pattern]
    | succ j =>
      by_cases he : j = i
      · subst j
        cases s <;> simp [state,spoke,cross,ends,pattern,Equiv.symm_apply_eq]
      · cases s <;> simp [state,spoke,cross,ends,pattern,he]
  rw [eq]
  refine ⟨even i _, fun hq k => ?_⟩
  have ht : ends q ∈ T := by unfold ends; split <;> assumption
  have hn : q.2 ≠ ends q := fun he => hq (he.symm ▸ ht)
  cases k using Fin.cases <;> simp [pattern,hn]

omit [DecidableEq Q] in
@[simp] theorem same (u : Mask Q) : add u u = zeroMask := by
  funext x
  simp [add,zeroMask]

theorem adjacent {p q : Q} (h : Adj d T p q) :
    Realizes d T (add (point p) (point q)) zeroMask := by
  obtain ⟨hp,hq,r,hr,i,j,rfl,rfl⟩ := h
  simpa only [same] using combine (edge r i hr hp) (edge r j hr hq)

theorem path {p q : Q} (h : ReflTransGen (Adj d T) p q) :
    Realizes d T (add (point p) (point q)) zeroMask := by
  induction h with
  | refl => rw [same]; exact empty
  | @tail a b _ hab ih =>
    have g := combine ih (adjacent hab)
    have cancel : add (add (point p) (point a)) (add (point a) (point b)) =
        add (point p) (point b) := by
      funext x
      simp [add]
    rwa [same,cancel] at g

def mask (S : Finset Q) : Mask Q := fun x => decide (x ∈ S)

def correction (S : Finset Q) (o : Q) : Mask Q :=
  if S.card % 2 = 0 then zeroMask else point o

theorem collect (o : Q) (hr : ∀ p ∈ T, ReflTransGen (Adj d T) o p)
    (S : Finset Q) (hs : S ⊆ T) :
    Realizes d T (add (mask S) (correction S o)) zeroMask := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : add (mask (∅ : Finset Q)) (correction ∅ o) = zeroMask := by
      funext x
      simp [add,mask,correction,zeroMask]
    rw [eq]
    exact empty
  | @insert p S hp ih =>
    have h := combine (ih (fun _ hx => hs (mem_insert_of_mem hx)))
      (path (hr p (hs (mem_insert_self _ _))))
    have eq : add (add (mask S) (correction S o)) (add (point o) (point p)) =
        add (mask (insert p S)) (correction (insert p S) o) := by
      funext x
      by_cases he : S.card % 2 = 0
      · have hne : (S.card + 1) % 2 ≠ 0 := by omega
        by_cases hx : x = p
        · subst x; simp [add,mask,point,correction,zeroMask,card_insert_of_notMem hp,he,hne,hp]
        · simp [add,mask,point,correction,zeroMask,card_insert_of_notMem hp,he,hne,hx]
      · have hne : (S.card + 1) % 2 = 0 := by omega
        by_cases hx : x = p
        · subst x; simp [add,mask,point,correction,zeroMask,card_insert_of_notMem hp,he,hne,hp]
        · simp [add,mask,point,correction,zeroMask,card_insert_of_notMem hp,he,hne,hx]
    rwa [same,eq] at h

theorem exists_window (hc : Connected d T) (S : Finset Q) (hs : S ⊆ T)
    (he : Even S.card) : ∃ A : Window d, A.T = T ∧ ∀ p, A.m p = decide (p ∈ S) := by
  obtain ⟨o,_,hr⟩ := hc
  have h := collect o hr S hs
  have eq : add (mask S) (correction S o) = mask S := by
    funext x
    simp [add,correction,zeroMask,Nat.even_iff.mp he]
  rw [eq] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨⟨T,mask S,b,fun q => (hb q).1,?_⟩,rfl,fun _ => rfl⟩
  intro q hq
  unfold legs
  change (univ.filter fun i => state d (mask S) zeroMask b q i = true) = ∅
  simp [(hb q).2 hq]

end
end IceEntropy.ParityPaths
