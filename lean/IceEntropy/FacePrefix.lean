module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Constructions

/-! Prefix rigidity for continuous one-sided face laws. The sign maps
need no continuity. Only the coding map P is assumed continuous. -/

public section
namespace IceEntropy.FacePrefix
open Filter Topology

abbrev Word := ℕ → Bool

def prepend (b : Bool) (w : Word) : Word
  | 0 => b
  | n + 1 => w n

def alternating (b : Bool) : Word
  | 0 => b
  | n + 1 => alternating (!b) n

theorem alt_step (b : Bool) :
    alternating b = prepend b (alternating (!b)) := by
  funext i
  cases i <;> simp [alternating, prepend]

/-- Keep the first n letters of w and append the entire tail v. -/
def splice (v : Word) : ℕ → Word → Word
  | 0, _ => v
  | n + 1, w => prepend (w 0) (splice v n (fun i => w (i + 1)))

theorem prefix_apply (v : Word) (n : ℕ) (w : Word) (i : ℕ) (hi : i < n) :
    splice v n w i = w i := by
  induction n generalizing i w with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (fun j => w (j + 1)) i (Nat.lt_of_succ_lt_succ hi)

theorem prefix_tendsto (v w : Word) :
    Tendsto (fun n => splice v n w) atTop (𝓝 w) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  exact (eventually_gt_atTop i).mono fun n hn => (prefix_apply v n w i hn).symm

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {P : Word → X} {T : Bool → X → X}
  (hc : Continuous P) (hp : ∀ b w, P (prepend b w) = T b (P w))

include hc hp

theorem of_common_fixed (v : Word) (hf : ∀ b, T b (P v) = P v) (w : Word) :
    P w = P v := by
  refine tendsto_nhds_unique_of_forall
    ((hc.tendsto w).comp (prefix_tendsto v w)) tendsto_const_nhds ?_
  intro n
  change P (splice v n w) = P v
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [splice, hp, ih, hf]

theorem of_constant_words (he : P (fun _ => true) = P (fun _ => false)) (w : Word) :
    P w = P (fun _ => true) := by
  have h (b : Bool) : T b (P (fun _ => b)) = P (fun _ => b) := by
    rw [← hp]
    congr 1
    funext i
    cases i <;> rfl
  refine of_common_fixed hc hp _ ?_ w
  intro b
  cases b
  · rw [he, h]
  · exact h true

theorem of_alternating_words (he : P (alternating true) = P (alternating false))
    (w : Word) : P w = P (alternating true) := by
  have h (b : Bool) : T b (P (alternating (!b))) = P (alternating b) := by
    rw [← hp, ← alt_step]
  refine of_common_fixed hc hp _ ?_ w
  intro b
  cases b
  · exact (h false).trans he.symm
  · exact (congrArg (T true) he).trans (h true)

/-- A fixed face in the image of P for a two-letter alternating block
must be the law of the corresponding infinite periodic word. -/
theorem alternating_of_fixed (v : Word) (b : Bool)
    (hf : T b (T (!b) (P v)) = P v) : P (alternating b) = P v := by
  have ht : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  refine tendsto_nhds_unique_of_forall
    ((hc.tendsto _).comp ((prefix_tendsto v (alternating b)).comp ht))
    tendsto_const_nhds ?_
  intro n
  change P (splice v (n + n) (alternating b)) = P v
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, Nat.succ_add, splice, hp, splice, hp]
    simpa only [alternating, Bool.not_not, ih] using hf

theorem of_two_blocks (v : Word) (hf : ∀ b, T b (T (!b) (P v)) = P v)
    (w : Word) : P w = P v := by
  have h (b : Bool) := alternating_of_fixed hc hp v b (hf b)
  exact (of_alternating_words hc hp ((h true).trans (h false).symm) w).trans (h true)

end IceEntropy.FacePrefix
