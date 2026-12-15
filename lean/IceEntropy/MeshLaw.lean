module

public import IceEntropy.MeshSurface
public import IceEntropy.PrismLawLimit

/-! Real finite face moments in mesh units, including the Jacobian
between the mesh potential and the raw prism potential. -/

@[expose] public section
namespace IceEntropy.Mesh
open Finset Prism Filter Topology SurfaceBlocks OpenRouting
open PairGraph (domain Tilt bulkP)
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {σ : ℕ → Bool}
  {T R d m : ℕ} {g : G → ℝ} {ε M η : ℝ}

def readLaw (x y : G) (σ : ℕ → Bool) (H P m : ℕ) (g : G → ℝ) :=
  law σ H P m (g ∘ proj x y) / ((P:ℝ)*P)

theorem readLaw_submod (x y : G) (σ : ℕ → Bool) (H P : ℕ) (hm : 0 < m) (f g : G → ℝ) :
    readLaw x y σ H P m (f ⊓ g) + readLaw x y σ H P m (f ⊔ g) ≤
      readLaw x y σ H P m f + readLaw x y σ H P m g := by
  unfold readLaw
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (law_submod σ H P hm (f ∘ proj x y) (g ∘ proj x y))
    (by positivity)

theorem readLaw_eq (x y : G) (σ : ℕ → Bool) (H P m d : ℕ) (g : G → ℝ) :
    readLaw x y σ H P m (magnify d g) =
      width d * (law σ H P m (potential x y d g) / unit d P) := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  rw [readLaw,show (magnify d g) ∘ proj x y = potential x y d g from rfl,unit]
  by_cases h : P = 0
  · simp [h]
  field_simp

theorem lift_potential {P : ℕ} (c : Chart x y P) (d : ℕ) (bg : ∀ z, |g z| ≤ M) :
    Cycle P (potential x y d g) ∧ ∀ p, |potential x y d g p| ≤ width d*M := by
  refine ⟨fun v p => by rw [potential,potential,c.period],?_⟩
  intro p
  rw [potential,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bg _) (by positivity)

theorem vol_eq (d T P : ℕ) :
    volume (T*width d) P = unit d P*T := by
  unfold unit volume
  push_cast
  ring

theorem avg_high (ht : 0 < T) (hr : 0 < R) (hd : 0 < d) (good : GoodSize d ε)
    (reg : Regular σ d) (c : Chart x y (R*width d)) (bg : ∀ z, |g z| ≤ M) (he : 0 < η) :
    ∀ᶠ m in atTop, ∃ A B, Torus σ (T*width d) (R*width d) A ∧ Averaged σ T R d A B ∧
      law σ (T*width d) (R*width d) m (potential x y d g) / unit d (R*width d) ≤
        pairing x y (R*width d) g A - amount d T (R*width d) (penalty B) +
          T*(rimFrac d+ε) + η := by
  have p := unit_pos d (Nat.mul_pos hr (Nat.succ_pos (2*d)))
  obtain ⟨per,b⟩ := lift_potential c d bg
  filter_upwards [law_high ht hr hd good reg per b (mul_pos p he)] with m h
  obtain ⟨A,B,a,e,t⟩ := h
  refine ⟨A,B,a,e,(div_le_iff₀ p).mpr ?_⟩
  rw [score_eq,vol_eq] at t
  linarith only [t]

theorem avg_low (ht : 0 < T) (hr : 0 < R) (hd : 0 < d) (good : GoodSize d ε)
    (reg : Regular σ d) (c : Chart x y (R*width d)) (bg : ∀ z, |g z| ≤ M) (he : 0 < η)
    {A : Rows} {f : ℕ → Raw → ℝ} (a : Trial σ (T*width d) (R*width d) A)
    (earn : Earns σ T R d A f) (per : ∀ k < T*width d, Cycle (R*width d) (f k)) :
    ∀ᶠ m in atTop, pairing x y (R*width d) g A - amount d T (R*width d) f ≤
      law σ (T*width d) (R*width d) m (potential x y d g) / unit d (R*width d) +
        T*(rimFrac d+ε) + η := by
  have p := unit_pos d (Nat.mul_pos hr (Nat.succ_pos (2*d)))
  obtain ⟨pg,b⟩ := lift_potential c d bg
  filter_upwards [law_low ht hr hd good reg pg b (mul_pos p he) a earn per] with m h
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ p]
  rw [score_eq,vol_eq] at h
  linarith only [h]

end
end IceEntropy.Mesh
