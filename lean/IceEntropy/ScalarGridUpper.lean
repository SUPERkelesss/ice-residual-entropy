module

public import IceEntropy.ScalarGridSubsequence
public import IceEntropy.ScalarGridExhaust

/-! A discrete upper bound on all fixed heights implies finite cost and the same bound in the limiting half-cylinder. -/

@[expose] public section
namespace IceEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

def Upper (f : ℕ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ a+ε

namespace Upper
variable {f g : ℕ → ℝ} {a b : ℝ} {j : ℕ → ℕ}

theorem of_limit (e : Tendsto f atTop (𝓝 a)) : Upper f a := by
  intro ε he
  exact (e.eventually (gt_mem_nhds (lt_add_of_pos_right a he))).mono fun _ hn => hn.le

theorem comp (h : Upper f a) (w : Tendsto j atTop atTop) : Upper (fun n => f (j n)) a :=
  fun _ he => w.eventually (h _ he)

theorem mono (h : Upper f a) (d : ∀ᶠ n in atTop, g n ≤ f n) : Upper g a := by
  intro ε he
  filter_upwards [d,h _ he] with n p q
  exact p.trans q

theorem enlarge (h : Upper f a) (l : a ≤ b) : Upper f b :=
  fun _ he => (h _ he).mono fun _ hn => hn.trans (add_le_add_left l _)

theorem le (h : Upper f a) (lim : Tendsto g atTop (𝓝 b))
    (d : ∀ᶠ n in atTop, g n ≤ f n) : b ≤ a :=
  le_of_forall_pos_le_add fun ε he => le_of_tendsto lim ((h.mono d) ε he)

theorem add (h : Upper f a) (k : Upper g b) : Upper (fun n => f n+g n) (a+b) := by
  intro ε he
  filter_upwards [h _ (half_pos he),k _ (half_pos he)] with n p q
  linarith only [p,q]

theorem add_small (h : Upper f a) (e : Tendsto g atTop (𝓝 0)) :
    Upper (fun n => f n+g n) a := by
  simpa only [add_zero] using h.add (of_limit e)

theorem squeeze (h : Upper f 0) (p : ∀ᶠ n in atTop, 0 ≤ f n) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h _ (half_pos he),p] with n hn d
  rw [Real.dist_eq,sub_zero,abs_of_nonneg d]
  linarith only [hn,he]

end Upper

variable {K l t : ℕ → ℕ} [∀ n, NeZero (K n)] [∀ n, NeZero (l n)]
  {a b s : ℝ} {U : P → ℝ} {V : ℕ → P → ℝ} {L : P → ℝ}

theorem lower (m : Material a b L) (u : Lip a b U)
    (v : ∀ n, Lip a b (V n)) (w : TendstoLocallyUniformly V U atTop)
    (hk : Tendsto K atTop atTop)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (div : ∀ n, ∀ᶠ j in atTop, K n ∣ N j)
    {C : ℝ} (h : ∀ H : ℕ, Upper (fun n => price (N n) (H*N n) L (V n)) C) :
    FiniteCost L (cell 1) U ∧ energy L (cell 1) U ≤ C := by
  obtain ⟨j,hj,d,z,e,l⟩ := select w div
  apply exhaust m u
  refine .of_forall fun H => ?_
  have lim := avg_limit (l := d) m.x.le m.z.le m.cont u (fun n => v (j n)) hk
    (.of_forall fun n => coord_multiple (K n) H) (l H)
  refine ((h H).comp hj).le lim (.of_forall fun n => ?_)
  rw [e,← mul_assoc]
  exact avg_le m.convex (v _)

end
end IceEntropy.ScalarGrid
