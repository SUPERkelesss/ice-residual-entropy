module

public import IceEntropy.LocalTrace

/-! Native finite state spaces and internal labels can vary along the
exhaustion. Only scalar rates pass to the limit, so no reindexing of
the transfer operator or its norm is necessary. -/

@[expose] public section
namespace IceEntropy.GeneralSlab
open Matrix TracePaths TileAction SeamPressure Filter Topology
open LocalTrace (total law law_nonneg law_sum observable mean trace_change)
open scoped Matrix.Norms.L2Operator
noncomputable section

structure Slab (n α : Type*) [Fintype n] [DecidableEq n] [Fintype α] (η B : ℝ) where
  m : ℕ
  r : ℕ
  volume : ℝ
  pos : 0 < volume
  K : n → n → α → ℝ
  weights : ∀ u v a, 0 ≤ K u v a
  partition : 0 < total K r
  L : ℝ
  upper : ‖transfer K‖ ≤ Real.exp L
  s : Fin m → Toggle n
  f : Fin m → n → n → α → ℝ
  perm : Local K s f
  bounded : ∀ i u v a, |f i u v a| ≤ B
  contact : ∀ i, η * total K r ≤ ((s i).op * (transfer K ^ r)).trace

variable {η B : ℝ}

namespace Slab
variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

def lowerRate (a : Slab n α η B) := Real.log (total a.K a.r) / a.volume
def upperRate (a : Slab n α η B) :=
  (Real.log (Fintype.card n) + ↑a.r * a.L) / a.volume
def frequency (a : Slab n α η B) := ↑a.r * ↑a.m / a.volume

theorem gain [Nonempty n] (a : Slab n α η B) (t : ℝ) (ht : 0 < t) (hs : t*B ≤ 1/2) :
    a.lowerRate + a.frequency * (t*η-(B^2+1/2)*t^2) ≤ a.upperRate := by
  have h := JensenInsertion.exp_le_expected_prod (law a.K a.r)
    (law_nonneg a.weights a.partition) (law_sum a.partition)
    (observable (r := a.r) a.f) (fun ij _ => a.bounded ij.2 _ _ _)
    (fun ij => by
      rw [mean a.perm ij]
      exact (le_div_iff₀ a.partition).mpr (a.contact ij.2)) ht hs
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  have hw : (List.finRange a.m).toFinset = Finset.univ := by ext; simp
  have hg := trace_gain (transfer a.K) a.L a.upper (fun i => (a.s i).op)
    (fun i => (a.s i).skew) (fun i => (a.s i).contraction)
    (List.finRange a.m) a.r t (Real.log (total a.K a.r)) η B (by
      rw [Real.exp_log a.partition, List.length_finRange,
        trace_change a.perm _ (List.nodup_finRange _) hw a.partition]
      exact mul_le_mul_of_nonneg_left h a.partition.le)
  rw [List.length_finRange] at hg
  unfold lowerRate frequency upperRate
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right hg a.pos.le

end Slab

theorem of_slabs {s t β : ℝ} {n α : ℕ → Type*}
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] [∀ k, Nonempty (n k)]
    [∀ k, Fintype (α k)] (a : ∀ k, Slab (n k) (α k) η B)
    (hs : Tendsto (fun k => (a k).lowerRate) atTop (𝓝 s))
    (ht : Tendsto (fun k => (a k).upperRate) atTop (𝓝 t))
    (hd : ∀ᶠ k in atTop, β ≤ (a k).frequency)
    (hβ : 0 < β) (hη : 0 < η) (hB : 0 ≤ B) : s < t :=
  strict_limit hs ht hd hβ hη hB fun x hx hx' =>
    Eventually.of_forall fun k => (a k).gain x hx hx'

end
end IceEntropy.GeneralSlab
