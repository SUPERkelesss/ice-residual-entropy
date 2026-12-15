module

public import IceEntropy.OpenBottom
public import IceEntropy.SurfaceTests

/-! The opposite side of the opening is read by reversing the word
and changing every sign. There is no complement in the mask. -/

@[expose] public section
namespace IceEntropy.OpenSheets
open Finset Layers OpenRouting IceWord CutTransfer Real Matrix
noncomputable section

def turn (u : List Bool) := u.reverse.map Bool.not

@[simp] theorem turn_turn (u : List Bool) : turn (turn u) = u := by
  simp [turn,← List.map_reverse,Function.comp_def]

@[simp] theorem turn_append (u v : List Bool) : turn (u++v) = turn v ++ turn u := by
  simp [turn]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem word_append (A : Mat Q) (u v : List Bool) :
    wordMat A (u++v) = wordMat A u * wordMat A v := by
  induction u with
  | nil => simp [wordMat_nil]
  | cons b u ih => rw [List.cons_append,wordMat_cons,wordMat_cons,ih,Matrix.mul_assoc]

theorem word_turn (A : Mat Q) (u : List Bool) :
    wordMat A (turn u) = (wordMat A u).transpose := by
  induction u with
  | nil => simp [turn,wordMat_nil]
  | cons b u ih =>
    rw [show turn (b::u) = turn u ++ [!b] by simp [turn],word_append,ih,
      wordMat_cons,wordMat_nil,wordMat_cons,Matrix.transpose_mul]
    cases b <;> simp

def repeats (u : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => u ++ repeats u n

theorem word_repeats (A : Mat Q) (u : List Bool) (n : ℕ) :
    wordMat A (repeats u n) = wordMat A u ^ n := by
  induction n with
  | zero => rw [repeats,wordMat_nil,pow_zero]
  | succ n ih => rw [repeats,word_append,ih,pow_succ']

theorem opposite (A : Mat Q) (T : Finset Q) (f : Mask Q → ℝ) :
    openSum A T (fun _ y => f y) = openSum A.transpose T (fun x _ => f x) := by
  rw [openSum,openSum,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact if_congr (forall_congr' fun _ => forall_congr' fun _ => eq_comm) rfl rfl

theorem mass_opposite (A : Mat Q) (T : Finset Q) : mass A T = mass A.transpose T :=
  opposite A T (fun _ => 1)

def tail (a b : List Bool) (n : ℕ) :=
  a ++ turn b ++ repeats (a ++ turn b) n

theorem total_turn (A : Mat Q) (a b : List Bool) (n : ℕ) :
    (wordMat A (a ++ turn b) ^ (n+1)).transpose = wordMat A (tail b a n) := by
  rw [Matrix.transpose_pow,← word_turn,turn_append,turn_turn,
    ← word_repeats,repeats,tail]

theorem law (q : Offsets Q) (x : List Bool) (b : Bool) (y : List Bool)
    (n : ℕ) (T : Finset Q) (g : Q → ℝ) :
    let v := x ++ turn (b::y)
    let left := x ++ turn (b::y) ++ repeats ((true::x) ++ turn (b::y)) n
    let right := y ++ turn (true::x) ++ repeats ((b::y) ++ turn (true::x)) n
    let F := observable T g
    let M := WordBasis.y q v n
    log (openSum M T (fun z _ => F z) / mass M T) =
      action (graph (order q true left)) (wired left.length T)
        (T.image (foot left.length)) (lift left.length g) ∧
    log (openSum M T (fun _ z => F z) / mass M T) =
      action (graph (order q b right)) (wired right.length T)
        (T.image (foot right.length)) (lift right.length g) := by
  intro v l r F M
  have e : M = wordMat (WordBasis.arrow q) (true::l) :=
    (word_repeats (WordBasis.arrow q) ((true::x) ++ turn (b::y)) (n+1)).symm
  have f : M.transpose = wordMat (WordBasis.arrow q) (b::r) :=
    total_turn _ (true::x) (b::y) n
  constructor
  · rw [e]
    exact action_eq _ _ _ _ _
  rw [opposite M T F,mass_opposite M T,f]
  exact action_eq _ _ _ _ _

end
end IceEntropy.OpenSheets
