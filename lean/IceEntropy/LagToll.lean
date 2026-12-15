module

public import IceEntropy.FastObstruction
import all IceEntropy.SquareCost

/-! The averaged slow problem has a square domain. Discarding the zero-mean fast current lowers the price, uniformly up to the faces. -/

@[expose] public section
namespace IceEntropy.Lag
open Finset Mesh Filter Topology
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP diamondCost diamond_bulk)
open LogGeometry DerivedDensities
open scoped BigOperators
noncomputable section

variable {b b' j x y v r ε : ℝ} {s : Bool} {R : ℝ → ℝ → ℝ} {F M : P → ℝ}

def toll (s : Bool) (b x : ℝ) := cost s b 0 x

theorem mem (s : Bool) (h : |b| ≤ 1/2) (k : |x| ≤ 1/2) :
    marks s b 0 x ∈ domain := by
  rw [marks_mem,abs_zero,add_zero]
  have e : |orient s x| = |x| := by cases s <;> simp
  exact ⟨h,k,(abs_sub _ _).trans (by rw [e]; linarith only [h,k])⟩

theorem bounds (s : Bool) (h : |b| ≤ 1/2) (k : |x| ≤ 1/2) :
    0 ≤ toll s b x ∧ toll s b x ≤ bulkP 0 := charge_bounds (mem s h k)

theorem formula (s : Bool) (b x : ℝ) :
    toll s b x = slice diamondCost (b,orient s x) := by
  simp only [toll,cost,charge,marks,slice,SquareCost.D,diamondCost,
    show orient s (0:ℝ) = 0 by cases s <;> simp,add_zero,sub_zero]

theorem reduce (h : marks s b j x ∈ domain) :
    toll s b x ≤ cost s b j x := by
  have e : marks s b (-j) x = marks s b j x ∘ Equiv.swap 1 2 := by
    funext i
    cases s <;> fin_cases i <;> simp [marks,Equiv.swap_apply_def] <;> ring
  have r : marks s b (-j) x ∈ domain := by
    rw [marks_mem,abs_neg]; exact marks_mem.mp h
  have k := charge_mix h r (r := 1/2) (by norm_num) (by norm_num)
  rw [← marks_mix,
    show (1-1/2)*b+1/2*b=b by ring,show (1-1/2)*j+1/2*(-j)=0 by ring,
    show (1-1/2)*x+1/2*x=x by ring,e,charge,charge,charge,PairGraph.swap_entropy _ _ h] at k
  unfold toll cost charge
  linarith only [k]

theorem compress (h : |b| ≤ 1/2) (k : |x| ≤ 1/2) (a : 0 ≤ r) (l : r ≤ 1) :
    toll s ((1-r)*b) ((1-r)*x) ≤ toll s b x := by
  have z := charge_mix (mem s h k) (mem s (b := 0) (x := 0) (by norm_num) (by norm_num)) a l
  rw [← marks_mix] at z
  simp only [mul_zero,add_zero] at z
  change _ ≤ (1-r)*toll s b x + r*cost s 0 0 0 at z
  rw [cost_zero,mul_zero,add_zero] at z
  exact z.trans (mul_le_of_le_one_left (bounds s h k).1 (sub_le_self _ a))

theorem uniform (he : 0 < ε) :
    ∃ r > 0, r ≤ 1 ∧ r ≤ ε ∧ ∀ s : Bool, ∀ b b' x : ℝ, |b| ≤ 1/2 →
      |b'| ≤ 1/2 → |x| ≤ 1/2 → |b'-b| ≤ 2*r → toll s b' x ≤ toll s b x+ε := by
  obtain ⟨f,c,h⟩ := square_extension diamond_bulk
  obtain ⟨δ,p,l⟩ := Metric.uniformContinuousOn_iff.mp
    ((LogLocal.compact_rect (1/2) (1/2)).uniformContinuousOn_of_continuous c.continuousOn) ε he
  refine ⟨min 1 (min ε (δ/4)),by positivity,min_le_left _ _,(min_le_right _ _).trans
    (min_le_left _ _),?_⟩
  intro s b b' x u v w a
  have t : |orient s x| ≤ 1/2 := by cases s <;> simpa using w
  have j := l (x := (b',orient s x)) ⟨v,t⟩ (y := (b,orient s x)) ⟨u,t⟩
    (by simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]; exact
      ⟨by linarith only [a,p,min_le_right (1:ℝ) (min ε (δ/4)),min_le_right ε (δ/4)],p⟩)
  rw [Real.dist_eq,h (show (b',orient s x) ∈ MixedSquare.square from ⟨v,t⟩),
    h (show (b,orient s x) ∈ MixedSquare.square from ⟨u,t⟩),← formula,← formula] at j
  linarith only [(abs_lt.mp j).2]

end
end IceEntropy.Lag
