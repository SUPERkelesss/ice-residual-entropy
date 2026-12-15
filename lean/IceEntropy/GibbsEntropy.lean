module

public import IceEntropy.GibbsVertex
public import IceEntropy.GibbsComplement
public import IceEntropy.GibbsExposure
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace IceEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

/-- Entropy per two-site cell in the fixed-current ensemble. -/
def entropy (a : Tilt) := ⨅ h : Tilt, bulkP h - work h a

theorem entropy_le (ha : a ∈ domain) (h : Tilt) : entropy a ≤ bulkP h - work h a := by
  apply ciInf_le (f := fun h => bulkP h - work h a)
  exact ⟨0,by rintro _ ⟨x,rfl⟩; exact sub_nonneg.mpr (support_zero x a ha)⟩

theorem le_entropy {z : ℝ} (u : ∀ h, z ≤ bulkP h - work h a) :
    z ≤ entropy a := le_ciInf u

theorem entropy_nonneg (ha : a ∈ domain) : 0 ≤ entropy a :=
  le_entropy (fun h => sub_nonneg.mpr (support_zero h a ha))

theorem entropy_max (ha : a ∈ domain) : entropy a ≤ bulkP 0 := by
  simpa [work] using entropy_le ha 0

theorem contact_iff (ha : a ∈ domain) :
    a ∈ contacts h ↔ entropy a + work h a = bulkP h := by
  constructor
  · intro x
    refine le_antisymm (le_sub_iff_add_le.mp (entropy_le ha h)) ?_
    rw [← sub_le_iff_le_add]
    apply le_entropy
    intro k
    have u := x.2 k
    rw [work_sub] at u
    linarith
  intro e
  refine ⟨ha,fun k => ?_⟩
  rw [← e,work_sub]
  linarith only [entropy_le ha k]

theorem entropy_usc : UpperSemicontinuousOn entropy domain := by
  intro x hx t lt
  obtain ⟨h,hh⟩ : ∃ h, bulkP h-work h x < t := by
    by_contra! no
    exact lt.not_ge (le_entropy no)
  have c : Continuous (fun x => bulkP h - work h x) := by unfold work; fun_prop
  filter_upwards [(c.continuousWithinAt (x := x) (s := domain)).eventually
    (gt_mem_nhds hh),self_mem_nhdsWithin] with y hy yin
  exact (entropy_le yin h).trans_lt hy

def mix (r s : ℝ) (a b : Tilt) : Tilt := fun i => r*a i + s*b i

theorem mix_mem (ha : a ∈ domain) (hb : b ∈ domain)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (one : r+s = 1) :
    mix r s a b ∈ domain := by
  constructor
  · intro i
    unfold mix
    exact ⟨add_nonneg (mul_nonneg hr (ha.1 i).1) (mul_nonneg hs (hb.1 i).1),
      by linarith only [one,mul_le_mul_of_nonneg_left (ha.1 i).2 hr,
        mul_le_mul_of_nonneg_left (hb.1 i).2 hs]⟩
  simp only [mix,sum_add_distrib,← mul_sum,ha.2,hb.2]
  linarith

theorem work_mix (h a b : Tilt) (r s : ℝ) :
    work h (mix r s a b) = r*work h a+s*work h b := by
  simp only [work,mix,mul_add,sum_add_distrib,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem entropy_mix (ha : a ∈ domain) (hb : b ∈ domain)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (one : r+s = 1) :
    r*entropy a+s*entropy b ≤ entropy (mix r s a b) := by
  apply le_entropy
  intro k
  rw [work_mix]
  linarith only [mul_le_mul_of_nonneg_left (entropy_le ha k) hr,
    mul_le_mul_of_nonneg_left (entropy_le hb k) hs,congrArg (fun x => x*bulkP k) one]

theorem complement_mem (ha : a ∈ domain) : 1-a ∈ domain := by
  refine ⟨fun i => ?_,?_⟩
  · simp only [Pi.sub_apply,Pi.one_apply]
    constructor <;> linarith only [(ha.1 i).1,(ha.1 i).2]
  simp only [Pi.sub_apply,Pi.one_apply,sum_sub_distrib,sum_const,card_univ,ha.2]
  norm_num

theorem entropy_complement (ha : a ∈ domain) : entropy (1-a) = entropy a := by
  have l {x : Tilt} (hx : x ∈ domain) : entropy x ≤ entropy (1-x) := by
    apply le_entropy
    intro k
    have z := entropy_le hx (-k)
    rw [bulkP_neg] at z
    simp only [work,Pi.neg_apply,neg_mul,sum_neg_distrib] at z
    simp only [work,Pi.sub_apply,Pi.one_apply,mul_sub,mul_one,sum_sub_distrib]
    linarith
  exact le_antisymm (by simpa using l (complement_mem ha)) (l ha)
end

end IceEntropy.PairGraph
