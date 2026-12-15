module

public import IceEntropy.WordCycle
public import IceEntropy.WordSandwichFinite
public import IceEntropy.BoxRates

/-! Physical periodic counts and normalized rates of arbitrary stacking words. -/

@[expose] public section
namespace IceEntropy.PeriodicRate
open WordCycle PhysicalBoxes ClosedIce Layers TorusGeometry TorusCount ColorVertex
open TracePaths IceWord Matrix Finset WordRates TorusRates Real
noncomputable section

variable (a b : ℕ) [NeZero a] [NeZero b]

theorem trace_count (s : Bool) (v : List Bool) (r : ℕ) :
    (wordMat (matrix (positive a b)) (s::v) ^ (r+1)).trace =
      2 ^ (2 * Fintype.card (Q a b) * (s::v).length * (r+1)) *
      ((network (graph (pattern (s::v)) a b (r+1))).count : ℝ) := by
  have he : (wordMat (matrix (positive a b)) (s::v) ^ (r+1)).trace =
      partition (graph (pattern (s::v)) a b (r+1)) w := by
    rw [trace_word, graph, Layers.contraction]
    refine sum_congr rfl fun x _ => prod_congr rfl fun z _ => ?_
    unfold offsets
    change _ = transfer (localWeight w
      (if (s::v).get z.2 then positive a b else negative a b)) _ _
    split <;> simp [matrix, negative, reversed]
  rw [he, color_to_arrow, partition_ice_eq_count]
  simp only [Site, Fintype.card_prod, Fintype.card_fin]
  ring

theorem rate_true (v : List Bool) (r : ℕ) :
    BoxRates.rate (pattern (true::v)) a b (r+1) =
      WordSandwichFinite.rate (positive a b) v r := by
  have hv := volume_pos (Q a b) (height v r)
  have he : volume (Q a b) (height v r) =
      ↑(2 * Fintype.card (Q a b) * (true::v).length * (r+1) : ℕ) := by
    unfold volume
    rw [← Nat.cast_add_one, height_succ]
    push_cast
    ring
  have hd : 2 * (Fintype.card (Fin (true::v).length) : ℝ) * a * b * ↑(r+1 : ℕ) =
      volume (Q a b) (height v r) := by
    rw [he]
    simp only [Q, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    push_cast
    ring
  have hp : (0:ℝ) < (network (graph (pattern (true::v)) a b (r+1))).count :=
    Nat.cast_pos.mpr (count_pos _)
  rw [BoxRates.rate_eq, hd, WordSandwichFinite.rate, block, trace_count,
    log_mul (by positivity) hp.ne', log_pow, ← he, add_div, mul_div_cancel_left₀ _ hv.ne']
  ring

theorem trace_flip (v : List Bool) (r : ℕ) :
    (wordMat (matrix (positive a b)) (v.map Bool.not) ^ r).trace =
      (wordMat (matrix (positive a b)) v ^ r).trace := by
  let M := matrix (positive a b)
  let e : Equiv.Perm (Mask (Q a b)) :=
    ⟨fun x p => x (-p), fun x p => x (-p), by intro x; funext p; simp,
      by intro x; funext p; simp⟩
  have h (v : List Bool) : wordMat M (v.map Bool.not) = (wordMat M v).submatrix e e := by
    induction v with
    | nil => ext i j; simp [wordMat_nil, Matrix.one_apply]
    | cons s v ih =>
      rw [List.map_cons, wordMat_cons, wordMat_cons, ih, ← submatrix_mul_equiv _ _ _ e]
      congr 1
      ext i j
      cases s
      · exact (inversion w j i).symm
      · exact (inversion w i j).symm
  have g : wordMat M (v.map Bool.not) ^ r = (wordMat M v ^ r).submatrix e e := by
    induction r with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ r ih => rw [pow_succ, pow_succ, ih, h, submatrix_mul_equiv]
  change (wordMat M (v.map Bool.not) ^ r).trace = _
  rw [g]
  exact Equiv.sum_comp e (fun i => (wordMat M v ^ r) i i)

theorem rate_false (v : List Bool) (r : ℕ) :
    BoxRates.rate (pattern (false::v)) a b (r+1) =
      BoxRates.rate (pattern (true::v.map Bool.not)) a b (r+1) := by
  have ht := trace_flip a b (false::v) (r+1)
  rw [List.map_cons, Bool.not_false, trace_count, trace_count] at ht
  simp only [List.length_cons, List.length_map] at ht
  have hc := mul_left_cancel₀ (by positivity : (2:ℝ) ^
    (2 * Fintype.card (Q a b) * (v.length + 1) * (r+1)) ≠ 0) ht
  rw [BoxRates.rate_eq, BoxRates.rate_eq, hc]
  simp only [Fintype.card_fin, List.length_cons, List.length_map]

end
end IceEntropy.PeriodicRate
