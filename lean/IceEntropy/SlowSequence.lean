module

public import IceEntropy.SlowStage

/-! Subsequences preserve the joint slow and fast data. Positive interior mass would provide the prohibited sequence of fast tests. -/

@[expose] public section
namespace IceEntropy.Slow
open Finset Mesh Filter Topology LogGeometry DerivedDensities
open ScalarGrid (coord price sample Upper)
open StepProblem (Reward normalized BoundedSlope)
open PairGraph (diamondCost diamond_bulk)
open Prism (width)
open scoped BigOperators
open PlaneClass (Lip Material Period FiniteCost cell energy)
open StepProblem (Optimal)
open ScalarGrid (ix ix_meas ix_mean pointwise)
open MeasureTheory
open Localize ThermodynamicLimit
noncomputable section

variable {L h H N j : ℕ → ℕ} [∀ n, NeZero (L n)] [∀ n, NeZero (N n)]
  {g δ β : ℕ → ℝ} {b : ∀ n, ZMod (L n) → ℝ} {Z : ℕ → P → ℝ}
  {R : ℝ → ℝ → ℝ} {F M W U : P → ℝ} {a c : ℝ}

theorem incompatible (ha : 0 < a) (hj : Tendsto j atTop atTop)
    (hn : Tendsto N atTop atTop) (hh : Tendsto H atTop atTop) (dv : Fast.Divisible N)
    (sg : Tendsto g atTop (𝓝 0)) (u : ∀ n, β n ∈ Set.Icc (a/2) (1/2-a/2))
    (v : ∀ n, Delivery (j n) (H n) (N n) (δ n) (g n) (β n)) : False := by
  obtain ⟨B,y,k,t,w⟩ := isCompact_Icc.tendsto_subseq u
  have f := t.tendsto_atTop
  have z : Fast.Frame (fun n => N (k n)) (H ∘ k) (β ∘ k) (g ∘ k)
      (fun n => (j (k n):ℝ)) B :=
    ⟨hn.comp f,hh.comp f,dv.sub f,sg.comp f,tendsto_natCast_atTop_atTop.comp (hj.comp f),w,
      (half_pos ha).trans_le y.1,y.2.trans_lt (sub_lt_self _ (half_pos ha)),
      fun _ => Nat.cast_nonneg _,fun n => ⟨_,(v (k n)).inside⟩⟩
  apply z.obstruction
  intro i hi
  filter_upwards [(hj.comp f).eventually (eventually_ge_atTop i)] with n l
  exact (v (k n)).witness i hi l

variable (s : ∀ n, Stage n (L n) (h n) (H n) (N n) (δ n) (g n) c (b n) (Z n) M W)
include s

theorem refining (t : Tendsto δ atTop (𝓝 0)) :
    Path (fun n => L n*N n) h Z M c W := by
  refine ⟨tendsto_atTop_mono (fun n => (s n).tall) tendsto_id,?_,fun n => (s n).lip,
    fun n => (s n).per,fun n => (s n).base,?_⟩
  · intro k hk
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ((s n).full.mul (N n)) k hk hn
  have l := t.const_mul (20*(|c|+1))
  rw [mul_zero] at l
  intro ε he
  filter_upwards [l.eventually (gt_mem_nhds he)] with n hn
  exact (s n).score.trans (add_le_add le_rfl hn.le)

theorem locate (t : Tendsto δ atTop (𝓝 0)) (hj : Tendsto j atTop atTop)
    (v : TendstoLocallyUniformly (Z ∘ j) U atTop) :
    Profiles (fun n => L (j n)) (fun n => b (j n)) (Z ∘ j) (δ ∘ j) U := by
  refine ⟨(tendsto_atTop_mono (fun n => (s n).slow) tendsto_id).comp hj,?_,
    fun n => (s (j n)).lip,v,t.comp hj,fun n => (s (j n)).close,fun n => (s (j n)).regular⟩
  intro k hk
  filter_upwards [hj.eventually (eventually_ge_atTop k)] with n hn
  exact (s (j n)).full k hk hn

theorem reject (t : Tendsto δ atTop (𝓝 0)) (hj : Tendsto j atTop atTop) (ha : 0 < a)
    (m : ∀ᶠ n in atTop, a ≤ massInside (b (j n))) : False := by
  have l := (t.comp hj).const_mul 7
  rw [mul_zero] at l
  obtain ⟨k,e⟩ := (m.and (l.eventually (gt_mem_nhds (half_pos ha)))).exists_forall_of_atTop
  let i := fun n => j (k+n)
  have f : Tendsto i atTop atTop := hj.comp
    (tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id)
  have y (n) := e (k+n) (Nat.le_add_right _ _)
  choose β u v using fun n => (s (i n)).test a ha (y n).2 (y n).1
  have z := squeeze_zero (fun n => (s n).pos.le) (fun n => (s n).small) t
  apply incompatible (N := fun n => N (i n)) (H := fun n => H (i n)) ha f
    (tendsto_atTop_mono (fun n => (s (i n)).fine) f)
    (tendsto_atTop_mono (fun n => (s (i n)).fast) f) _ (z.comp f) u v
  intro r hr
  filter_upwards [f.eventually (eventually_ge_atTop r)] with n hn
  exact (s (i n)).odd r hr hn

end
end IceEntropy.Slow
