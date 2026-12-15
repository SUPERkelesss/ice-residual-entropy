module

public import IceEntropy.ColourCone
public import IceEntropy.TorusCount

/-! Changing the routing on D source ports costs at most one bit per
port. Pinning the source colours makes both target colourings equal. -/

@[expose] public section
namespace IceEntropy.Rewire
open ClosedIce ColorVertex PositiveExpansion Finset
noncomputable section

variable {N : Type*} (e e' : Routing N) (D : Finset (N × Fin 4))
  (h : ∀ p ∉ D, e p = e' p)

include h in
theorem send_eq (x : N → Ports) (hx : ∀ p ∈ D, x p.1 p.2 = false) :
    send e x = send e' x := by
  funext v i
  rw [send_apply,send_apply]
  by_cases he : e.symm (v,i) = e'.symm (v,i)
  · rw [he]
  have h₁ : e.symm (v,i) ∈ D := by
    by_contra hn
    apply he
    apply e'.injective
    rw [← h _ hn, e.apply_symm_apply,e'.apply_symm_apply]
  have h₂ : e'.symm (v,i) ∈ D := by
    by_contra hn
    apply he
    apply e.injective
    rw [h _ hn,e.apply_symm_apply,e'.apply_symm_apply]
  rw [hx _ h₁,hx _ h₂]

variable [Fintype N] [DecidableEq N]
include h

theorem partition_le : partition e w ≤ 2^D.card * partition e' w := by
  have hu := Cone.prod univ (fun i (x : N → Ports) => w (x i))
    (fun i => ColourCone.vertex _ (fun _ _ => rfl))
  have hv := Cone.prod univ (fun i (x : N → Ports) => w (send e x i))
    (fun i => ColourCone.vertex _ (fun _ _ => rfl))
  have hp := Cone.pins D (fun p (x : N → Ports) => x p.1 p.2)
    (fun _ _ _ => rfl) (hu.mul hv)
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold partition
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    rw [send_eq e e' D h x hx]
    exact le_rfl
  · have nn (y : N → Ports) : 0 ≤ weight w y :=
      prod_nonneg fun _ _ => Nat.cast_nonneg _
    exact mul_nonneg (nn _) (nn _)

theorem count_le :
    ((network e).count : ℝ) ≤ 2^D.card * ((network e').count : ℝ) := by
  have hp := partition_le e e' D h
  rw [color_to_arrow,color_to_arrow,partition_ice_eq_count,partition_ice_eq_count,
    mul_left_comm ((2:ℝ)^D.card)] at hp
  exact le_of_mul_le_mul_left hp (by positivity)

theorem log_le :
    Real.log (network e).count - Real.log (network e').count ≤ D.card * Real.log 2 := by
  have hp := Real.log_le_log (Nat.cast_pos.mpr (TorusCount.count_pos e)) (count_le e e' D h)
  rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (TorusCount.count_pos e')).ne',
    Real.log_pow] at hp
  exact sub_le_iff_le_add.mpr hp

theorem log_bound :
    |Real.log (network e).count - Real.log (network e').count| ≤ D.card * Real.log 2 := by
  apply abs_sub_le_iff.mpr
  exact ⟨log_le e e' D h,log_le e' e D (fun p hp => (h p hp).symm)⟩

end
end IceEntropy.Rewire
