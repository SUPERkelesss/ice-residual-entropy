module

public import IceEntropy.TileAction
public import IceEntropy.MarkedPath
import all IceEntropy.SeamPressure

/-!
From one-sheet relabelling to multiple seams at positive density.
The unperturbed trace defines the probability measure on marked paths.
The only sign-sensitive input is the trace with just one mask mismatch.
-/

@[expose] public section
namespace IceEntropy.LocalTrace
open Matrix TracePaths TileAction SeamPressure Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n α ι : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    [Fintype ι] [DecidableEq ι] {K : n → n → α → ℝ} {s : ι → Toggle n}
    {f : ι → n → n → α → ℝ} {r : ℕ}

def observable (f : ι → n → n → α → ℝ) (ij : Fin r × ι) (p : Path n α r) : ℝ :=
  f ij.2 (src p ij.1) (dst p ij.1) (label p ij.1)

omit [Fintype n] [Fintype α] [DecidableEq ι] in
theorem path_change (K : n → n → α → ℝ) (f : ι → n → n → α → ℝ)
    (t : ℝ) (p : Path n α r) :
    weight (tilted K f Finset.univ t) p =
      weight K p * ∏ ij, (1 + t * observable f ij p) := by
  unfold weight tilted observable
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, mul_assoc]

def total (K : n → n → α → ℝ) (r : ℕ) : ℝ := (transfer K ^ r).trace

def law (K : n → n → α → ℝ) (r : ℕ) (p : Path n α r) : ℝ :=
  weight K p / total K r

theorem law_nonneg (hk : ∀ u v a, 0 ≤ K u v a) (hz : 0 < total K r)
    (p : Path n α r) : 0 ≤ law K r p := by
  unfold law weight
  exact div_nonneg (mul_nonneg (by split <;> norm_num)
    (Finset.prod_nonneg fun i _ => hk _ _ _)) hz.le

theorem law_sum (hz : 0 < total K r) : ∑ p, law K r p = 1 := by
  simp only [law, ← Finset.sum_div, ← trace_pow]
  exact div_self hz.ne'

theorem trace_change (h : Local K s f) (w : List ι) (hw : w.Nodup)
    (ha : w.toFinset = Finset.univ) (hz : 0 < total K r) (t : ℝ) :
    testTrace (transfer K) (fun i => (s i).op) w r t =
      total K r * ∑ p, law K r p * ∏ ij, (1 + t * observable f ij p) := by
  have he : insertions (fun i => (s i).op) w t * transfer K =
      transfer (tilted K f Finset.univ t) := by
    rw [← ha]
    exact sheet h w hw t
  unfold testTrace
  rw [he,trace_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [path_change,law,← mul_assoc,mul_div_cancel₀ _ hz.ne']

omit [Fintype ι] [DecidableEq ι] in
theorem single (h : Local K s f) (i : ι) :
    transfer (fun u v a => K u v a * f i u v a) =
      (s i).op * transfer K := by
  ext u v
  rw [Toggle.row]
  simp only [transfer,Matrix.of_apply]
  rw [← Equiv.sum_comp (h.perm i u v) (K ((s i).flip u) v), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (h.term _ _ _ _).symm

/-- Difference of the two cut amplitudes at a fixed layer. -/
theorem cut_difference (s : Toggle n) (e : n → Prop) [DecidablePred e]
    (he : ∀ u, s.sign u = (if e u then (1 : ℝ) else 0) -
      (if e (s.flip u) then 1 else 0)) (X : Matrix n n ℝ) :
    (s.op * X).trace =
      (∑ u, if e u then X (s.flip u) u else 0) -
      (∑ u, if e u then X u (s.flip u) else 0) := by
  let flip : n ≃ n := ⟨s.flip,s.flip,s.inv,s.inv⟩
  rw [← Equiv.sum_comp flip (fun u => if e u then X u (s.flip u) else 0),
    ← Finset.sum_sub_distrib]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro u _
  change (s.op * X) u u = (if e u then _ else _) -
    (if e (s.flip u) then X (s.flip u) (s.flip (s.flip u)) else _)
  rw [Toggle.row, he, s.inv u, sub_mul]
  simp only [ite_mul, one_mul, zero_mul]


omit [Fintype ι] [DecidableEq ι] in
theorem mean (h : Local K s f) (ij : Fin r × ι) :
    (∑ p : Path n α r, law K r p * observable f ij p) =
      ((s ij.2).op * (transfer K ^ r)).trace / total K r := by
  simp only [law, observable, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [marked_trace K (f ij.2) ij.1, single h ij.2, mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt ij.1.isLt))]

/-- One block of a finite cylinder. The final condition on the mean only
uses a single cut at a single height, separately for each position. -/
structure Slab (η B : ℝ) where
  d : ℕ
  c : ℕ
  m : ℕ
  r : ℕ
  volume : ℝ
  pos : 0 < volume
  K : Fin (d+1) → Fin (d+1) → Fin c → ℝ
  weights : ∀ u v a, 0 ≤ K u v a
  partition : 0 < total K r
  L : ℝ
  upper : ‖transfer K‖ ≤ Real.exp L
  s : Fin m → Toggle (Fin (d+1))
  f : Fin m → Fin (d+1) → Fin (d+1) → Fin c → ℝ
  perm : Local K s f
  bounded : ∀ i u v a, |f i u v a| ≤ B
  contact : ∀ i, η * total K r ≤ ((s i).op * (transfer K ^ r)).trace

variable {η B : ℝ}

def Slab.array (a : Slab η B) : ArrayData η B :=
  let Ω := Path (Fin (a.d+1)) (Fin a.c) a.r
  let e := (Fintype.equivFin Ω).symm
  { d := a.d, m := a.m, r := a.r, c := Fintype.card Ω
    volume := a.volume, pos := a.pos
    K := transfer a.K, L := a.L, Z := Real.log (total a.K a.r), upper := a.upper
    C := fun i => (a.s i).op
    skew := fun i => (a.s i).skew
    contraction := fun i => (a.s i).contraction
    p := fun x => law a.K a.r (e x)
    prob := fun x => law_nonneg a.weights a.partition _
    mass := (e.sum_comp (law a.K a.r)).trans (law_sum a.partition)
    f := fun ij x => observable a.f ij (e x)
    bounded := fun ij x => a.bounded ij.2 _ _ _
    mean := by
      intro ij
      rw [e.sum_comp (fun p => law a.K a.r p * observable a.f ij p), mean a.perm ij]
      exact (le_div_iff₀ a.partition).mpr (a.contact ij.2)
    repr := by
      intro t
      have hl : (List.finRange a.m).toFinset = Finset.univ := by ext; simp
      rw [Real.exp_log a.partition,
        trace_change a.perm _ (List.nodup_finRange _) hl a.partition]
      exact congrArg (fun x => total a.K a.r * x)
        (e.sum_comp (fun p => law a.K a.r p *
          ∏ ij, (1 + t * observable a.f ij p))).symm }

theorem of_slabs {s t β : ℝ} (a : ℕ → Slab η B)
    (hs : Tendsto (fun n => Real.log (total (a n).K (a n).r)/(a n).volume) atTop (𝓝 s))
    (ht : Tendsto (fun n => (Real.log (↑(a n).d+1) + ↑(a n).r*(a n).L)/(a n).volume)
        atTop (𝓝 t))
    (hd : ∀ᶠ n in atTop, β ≤ ↑(a n).r*↑(a n).m/(a n).volume)
    (hβ : 0 < β) (hη : 0 < η) (hB : 0 ≤ B) : s < t :=
  of_arrays (fun n => (a n).array) hs ht hd hβ hη hB

end
end IceEntropy.LocalTrace
