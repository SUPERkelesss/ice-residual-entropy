module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Two variational steps of transverse-response.md, sections 4 and 5.

The first argument identifies the two trial spaces by flipping the free
third component in a slab, so the two signs share a domain. Equality of
the best scores and weak convergence of slab integrals force a zero limit.
The second argument passes from optimality for linear trace rewards to
optimality for a prescribed trace, with no strict feasibility at the face.

The construction of the half-space variational problem, the localization
theorem, convergence of optimizers and the corner test remain written proofs.
-/

public section
namespace IceEntropy.TransverseResponse
open Filter Topology Set Finset
noncomputable section

variable {α : Type*}

/-- Compare at the positive optimizer and at the pulled-back negative optimizer.
The common part of the two objectives includes all terms from outside the slab. -/
theorem flip (base I : α → ℝ) (x y : α) (g t mP mM : ℝ) (hg : 0 < g)
    (positive : ∀ z, base z + g*I z + t*mP ≤ base x + g*I x + t*mP)
    (negative : ∀ z, base z - g*I z + t*mM ≤ base y - g*I y + t*mM)
    (eq : base x + g*I x + t*mP = base y - g*I y + t*mM) :
    I y ≤ t*(mM-mP)/(2*g) ∧ t*(mM-mP)/(2*g) ≤ I x := by
  rw [le_div_iff₀ (by positivity : 0 < 2*g), div_le_iff₀ (by positivity : 0 < 2*g)]
  constructor <;> linarith [positive y, negative x]

/-- The minimum of the zero-force cost is F. At force g the gain is
bounded by g times the magnitude of the selected background component. -/
theorem background {F m g r : ℕ → ℝ} (hg : ∀ n, 0 < g n)
    (hn : ∀ n, 0 ≤ F n-m n) (hu : ∀ n, F n-m n ≤ g n*r n)
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (F n-m n)/g n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (hn n) (hg n).le) (fun n => ?_) hr
  exact (div_le_iff₀ (hg n)).mpr (by rw [mul_comm]; exact hu n)

/-- Weak convergence of the two actual slab integrals after the flip
suffices for the first variation. No convergence of gradients is needed. -/
theorem vanishing {A : ℕ → Type*} (base I : ∀ n, A n → ℝ)
    (x y : ∀ n, A n) (g F mP mM rP rM : ℕ → ℝ) (t z : ℝ)
    (hg : ∀ n, 0 < g n)
    (hp : ∀ n, 0 ≤ F n-mP n ∧ F n-mP n ≤ g n*rP n)
    (hm : ∀ n, 0 ≤ F n-mM n ∧ F n-mM n ≤ g n*rM n)
    (hP : Tendsto rP atTop (𝓝 0)) (hM : Tendsto rM atTop (𝓝 0))
    (positive : ∀ n u, base n u + g n*I n u + t*mP n ≤
      base n (x n) + g n*I n (x n) + t*mP n)
    (negative : ∀ n u, base n u - g n*I n u + t*mM n ≤
      base n (y n) - g n*I n (y n) + t*mM n)
    (eq : ∀ n, base n (x n) + g n*I n (x n) + t*mP n =
      base n (y n) - g n*I n (y n) + t*mM n)
    (hx : Tendsto (fun n => I n (x n)) atTop (𝓝 z))
    (hy : Tendsto (fun n => I n (y n)) atTop (𝓝 z)) :
    z = 0 := by
  have bounds (n : ℕ) := flip (base n) (I n) (x n) (y n) (g n) t (mP n) (mM n)
    (hg n) (positive n) (negative n) (eq n)
  have hlim : Tendsto (fun n => t*(mM n-mP n)/(2*g n)) atTop (𝓝 0) := by
    have hl := background hg (fun n => (hp n).1) (fun n => (hp n).2) hP
    have hr := background hg (fun n => (hm n).1) (fun n => (hm n).2) hM
    have heq : (fun n => t*(mM n-mP n)/(2*g n)) =
        fun n => t/2*((F n-mP n)/g n-(F n-mM n)/g n) := by
      funext n
      rw [← sub_div, div_mul_eq_div_div]
      ring
    rw [heq]
    simpa using (hl.sub hr).const_mul (t/2)
  exact le_antisymm (le_of_tendsto_of_tendsto hy hlim
    (Eventually.of_forall fun n => (bounds n).1))
    (le_of_tendsto_of_tendsto hlim hx (Eventually.of_forall fun n => (bounds n).2))

/-- The observations v i are the moments of the difference of the
bottom trace from the desired trace. -/
def penalty (v : ℕ → α → ℝ) (n : ℕ) (x : α) : ℝ :=
  (n : ℝ) * ∑ i ∈ Finset.range n, (v i x)^2

/-- This form of convexity works even on the type of finite-energy
admissible fields, which need not have an ambient vector space instance. -/
def Mixable (E : α → ℝ) (v : ℕ → α → ℝ) : Prop :=
  ∀ x y : α, ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ z : α,
    E z ≤ E x + t*(E y - E x) ∧ ∀ i, v i z = v i x + t*(v i y - v i x)

/-- Every minimizer of the quadratic penalty problem also minimizes
the linearized functional with the displayed finite set of weights. -/
theorem linearization {E : α → ℝ} {v : ℕ → α → ℝ} (hm : Mixable E v)
    (n : ℕ) (x : α) (hmin : ∀ y, E x + penalty v n x ≤ E y + penalty v n y) :
    let w := fun i => 2 * (n : ℝ) * v i x
    ∀ y, E x + ∑ i ∈ Finset.range n, w i * v i x ≤
         E y + ∑ i ∈ Finset.range n, w i * v i y := by
  intro w y
  let L := fun z => E z + ∑ i ∈ Finset.range n, w i * v i z
  let D := (n : ℝ) * ∑ i ∈ Finset.range n, (v i y - v i x)^2
  have hs (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : L x ≤ L y + t*D := by
    obtain ⟨z, hz, hv⟩ := hm x y t ht ht'
    have hex :
        E x + t*(E y - E x) + penalty v n z - (E x + penalty v n x) =
          t * (L y + t*D - L x) := by
      have hp :
          penalty v n z = penalty v n x +
            t*((∑ i ∈ Finset.range n, w i * v i y) -
               (∑ i ∈ Finset.range n, w i * v i x) + t*D) := by
        unfold penalty D
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hv i]
        unfold w
        ring
      rw [hp]
      unfold L
      ring
    have h0 : 0 ≤ t * (L y + t*D - L x) := by rw [← hex]; linarith [hmin z]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 ht)
  have hlim : Tendsto (fun k : ℕ => L y + 1/((k : ℝ)+1)*D) atTop (𝓝 (L y)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const D
      |>.const_add (L y)
  apply ge_of_tendsto' hlim
  intro k
  exact hs _ (by positivity) ((div_le_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr
    (by linarith [(Nat.cast_nonneg (α := ℝ) k)]))

/-- A fixed bound on all the increasing quadratic penalties forces
every tested moment to be zero. -/
theorem all_moments {v : ℕ → α → ℝ} {x : α} {C : ℝ}
    (h : ∀ n, penalty v n x ≤ C) : ∀ i, v i x = 0 := by
  intro i
  by_contra hi
  have hsq : 0 < (v i x)^2 := sq_pos_of_ne_zero hi
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(v i x)^2)
  let n := max k (i+1)
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left k (i+1))
  have hin : i ∈ Finset.range n := Finset.mem_range.mpr (le_max_right k (i+1))
  have hgt := (div_lt_iff₀ hsq).mp (lt_of_lt_of_le hk hkn)
  have hs : (v i x)^2 ≤ ∑ j ∈ Finset.range n, (v j x)^2 :=
    Finset.single_le_sum (f := fun j => (v j x)^2) (fun _ _ => sq_nonneg _) hin
  exact (not_le.mpr hgt) ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans (h n))

/-- Prescribing the bottom trace. The input identity for linear tests
extends to the unique constrained optimizer, including saturated traces.
Compactness is needed only on the sublevel at the constrained optimum. -/
theorem prescribed [TopologicalSpace α] (E I : α → ℝ) (v : ℕ → α → ℝ)
    (x₀ : α) (hm : Mixable E v) (hE : LowerSemicontinuous E)
    (hI : Continuous I) (hv : ∀ i, Continuous (v i))
    (hn : ∀ x, 0 ≤ E x) (hc : IsCompact {x | E x ≤ E x₀})
    (ht : ∀ i, v i x₀ = 0)
    (hu : ∀ x, E x ≤ E x₀ → (∀ i, v i x = 0) → x = x₀)
    (hlin : ∀ n : ℕ, ∀ w : ℕ → ℝ, ∀ x : α,
      (∀ y, E x + ∑ i ∈ Finset.range n, w i * v i x ≤
            E y + ∑ i ∈ Finset.range n, w i * v i y) → I x = 0) :
    I x₀ = 0 := by
  let K := {x | E x ≤ E x₀}
  let Φ := fun n x => E x + penalty v n x
  let s := fun n => {x | Φ n x ≤ E x₀} ∩ {x | I x = 0}
  have hφ (n) : LowerSemicontinuous (Φ n) := by
    have hp : Continuous (penalty v n) :=
      continuous_const.mul (continuous_finsetSum (Finset.range n)
        (f := fun i x => (v i x)^2) (fun i _ => (hv i).pow 2))
    exact hE.add hp.lowerSemicontinuous
  have hbound (n x) : E x ≤ Φ n x := by
    have hp : 0 ≤ penalty v n x := mul_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    exact le_add_of_nonneg_right hp
  have hzero (n) : Φ n x₀ = E x₀ := by simp [Φ,penalty,ht]
  have ht₀ : x₀ ∈ K := by change E x₀ ≤ E x₀; exact le_rfl
  have hne (n) : (s n).Nonempty := by
    obtain ⟨x,_,hmin⟩ := (hφ n).lowerSemicontinuousOn K |>.exists_isMinOn ⟨x₀,ht₀⟩ hc
    have hx : Φ n x ≤ E x₀ := (hmin ht₀).trans_eq (hzero n)
    have hg (y) : Φ n x ≤ Φ n y := by
      by_cases hy : y ∈ K
      · exact hmin hy
      · exact hx.trans ((le_of_not_ge hy).trans (hbound n y))
    exact ⟨x,hx,hlin n _ x (linearization hm n x hg)⟩
  have hdec (n) : s (n+1) ⊆ s n := by
    rintro x ⟨hx,hi⟩
    have hp : penalty v n x ≤ penalty v (n+1) x := by
      unfold penalty
      rw [Finset.sum_range_succ]
      exact mul_le_mul_of_nonneg (by exact_mod_cast n.le_succ)
        (le_add_of_nonneg_right (sq_nonneg _)) (Nat.cast_nonneg n)
        (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    exact ⟨(add_le_add_right hp (E x)).trans hx,hi⟩
  have hclosed (n) : IsClosed (s n) :=
    ((hφ n).isClosed_preimage (E x₀)).inter (isClosed_eq hI continuous_const)
  have hcomp : IsCompact (s 0) := by
    simpa only [s,Φ,penalty,Nat.cast_zero,zero_mul,add_zero] using
      hc.inter_right (isClosed_eq hI (continuous_const (y := (0 : ℝ))))
  obtain ⟨x,hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s hdec hne hcomp hclosed
  have hx' := Set.mem_iInter.mp hx
  have hmom : ∀ i, v i x = 0 := all_moments (C := E x₀)
    (fun n => (le_add_of_nonneg_left (hn x)).trans (hx' n).1)
  have heq := hu x ((hbound 0 x).trans (hx' 0).1) hmom
  rw [← heq]
  exact (hx' 0).2

end
end IceEntropy.TransverseResponse
