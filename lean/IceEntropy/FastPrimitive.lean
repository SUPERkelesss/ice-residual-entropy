module

public import IceEntropy.FastIdentify

/-! Cumulative bottom currents are linear probes whose total variation is uniformly bounded, including at the circular seam. -/

@[expose] public section
namespace IceEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open PlaneClass (anchor Lip Material Period FiniteCost cell Cylinder)
open PlaneClass (energy)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {R : ℝ → ℝ → ℝ} {F M U : P → ℝ} {ξ b j y : ℝ}
  {u v : ZMod N → ℝ} {T : ℕ → ℝ} {i : ℕ} {w : ℝ}

def test (N i : ℕ) : ZMod N → ℝ := Slow.ramp i 1 0

def primitive (u : ZMod N → ℝ) (i : ℕ) := dot (test N i) u

theorem primitive_eq (u : ZMod N → ℝ) (a : i ≤ N) :
    primitive u i = (∑ x ∈ range i, u x)/N := by
  rw [primitive,dot,Slow.zavg,expect_eq_sum_div_card,card_range]
  congr 1
  have e : (range N).filter (· < i) = range i := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  rw [← e,sum_filter]
  apply sum_congr rfl
  intro x hx
  simp [test,Slow.ramp,ZMod.val_natCast_of_lt (mem_range.mp hx)]

theorem primitive_bottom (p : Presents N t U V) (h : i ≤ N) :
    primitive (V.b 0) i = U (ScalarGrid.coord N i,0)-U 0 :=
  (primitive_eq _ h).trans (p.bottom h)

theorem primitive_bound (a : half u) (i : ℕ) : |primitive u i| ≤ 1/2 := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun p _ => ?_)
  have h := Slow.ramp_bound i 1 0 p
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by simpa [test] using h)).trans (a p)

theorem test_budget (N i : ℕ) [NeZero N] : Budget N 1 0 4 (test N i) := by
  constructor
  · intro p
    have l := Slow.ramp_bound i 1 0 p
    unfold test
    exact l.trans (by norm_num)
  intro v hv
  rcases hv with rfl|rfl
  · have h := Slow.ramp_shift (M := N) (w := i) (A := 1) (v := 0) 1
    norm_num at h
    unfold test
    refine (mul_le_mul_of_nonneg_left h (res_pos N).le).trans_eq ?_
    have := res_pos N
    field_simp
  simp [gap,slide]

theorem primitive_chord (u v : ZMod N → ℝ) (r : ℝ) (i : ℕ) :
    primitive (chord r u v) i = primitive u i + r*dot (test N i) (v-u) := by
  simp only [primitive,dot,chord,Pi.sub_apply,mul_expect,← expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

theorem budget_avg {ι : Type} {s : Finset ι} {A : ι → ZMod N → ℝ} (a : s.Nonempty)
    (h : ∀ i ∈ s, Budget N 1 0 D (A i)) :
    Budget N 1 0 D (fun x => 𝔼 i ∈ s, A i x) := by
  refine ⟨fun x => (abs_expect_le _ _).trans (expect_le a fun i hi => (h i hi).size x),?_⟩
  intro v hv
  simp only [gap,slide,← expect_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (expect_le_expect fun _ _ => abs_expect_le _ _)
    (res_pos N).le).trans ?_
  rw [expect_comm,mul_expect]
  exact expect_le a fun i hi => (h i hi).var _ hv

end
end IceEntropy.Fast
