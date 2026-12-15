module

public import IceEntropy.LayerToggles
public import IceEntropy.TorusGeometry
public import IceEntropy.TranslatePacking

/-! Translating a window preserves every single-insertion trace. -/

@[expose] public section
namespace IceEntropy.WindowTranslation

open TorusGeometry LayerToggles Layers ColorVertex TracePaths TileAction Finset
noncomputable section

variable {a b : ℕ}
  (A : Window (positive a b)) (z : Q a b)

theorem shifted_legs (q : Bool × Q a b) :
    legs (positive a b) (fun p => A.m (p-z)) (fun p => A.b (p-z)) q =
      legs (positive a b) A.m A.b (q.1,q.2-z) := by
  have h (i : Fin 3) (p : Q a b) :
      (positive a b i).symm p - z = (positive a b i).symm (p-z) := by
    apply (positive a b i).injective
    rw [Equiv.apply_symm_apply]
    change ((positive a b i).symm p - z) + step a b i = p - z
    rw [sub_eq_add_neg, add_right_comm, sub_eq_add_neg]
    exact congrArg (· + -z) ((positive a b i).apply_symm_apply p)
  have hc : cross (positive a b) (fun p => A.b (p-z)) q.2 =
      cross (positive a b) A.b (q.2-z) := by
    funext i
    exact congrArg (fun p => A.b p i) (h i q.2)
  have hs : state (positive a b) (fun p => A.m (p-z)) (fun _ => false)
      (fun p => A.b (p-z)) q =
      state (positive a b) A.m (fun _ => false) A.b (q.1,q.2-z) := by
    simp only [state, bundle, hc]
  exact congrArg (fun x : Ports => univ.filter (fun i => x i = true)) hs

def shiftWindow : Window (positive a b) where
  T := TranslatePacking.shift A.T z
  m p := A.m (p-z)
  b p := A.b (p-z)
  even q := by rw [shifted_legs]; exact A.even _
  outside q h := by
    rw [shifted_legs]
    apply A.outside
    exact fun hm => h (mem_image.mpr ⟨q.2-z, hm, sub_add_cancel _ _⟩)

theorem card_shiftWindow : (shiftWindow A z).T.card = A.T.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

def shiftMask : Equiv.Perm (Mask (Q a b)) where
  toFun u p := u (p-z)
  invFun u p := u (p+z)
  left_inv u := by funext p; simp
  right_inv u := by funext p; simp

theorem shift_bit (back : Bool) (u : Mask (Q a b)) :
    (shiftWindow A z).bit back (shiftMask z u) = A.bit back u := by
  have he : (shiftWindow A z).event back (shiftMask z u) ↔ A.event back u := by
    unfold Window.event Window.blank
    have heq : (if back then change (shiftWindow A z).m (shiftMask z u) else shiftMask z u) =
        shiftMask z (if back then change A.m u else u) := by cases back <;> rfl
    rw [heq]
    constructor
    · intro h p hp
      have h' := h (p+z) (mem_image.mpr ⟨p,hp,rfl⟩)
      simpa only [shiftMask, Equiv.coe_fn_mk, add_sub_cancel_right] using h'
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      simpa only [shiftMask, Equiv.coe_fn_mk, add_sub_cancel_right] using h q hq
  by_cases h : A.event back u
  · simp [Window.bit, h, he.mpr h]
  · simp [Window.bit, h, he.not.mpr h]

variable [NeZero a] [NeZero b]

theorem translation_pow (F : Ports → ℝ) (r : ℕ) (u v : Mask (Q a b)) :
    (transfer (localWeight F (positive a b)) ^ r) (shiftMask z u) (shiftMask z v) =
      (transfer (localWeight F (positive a b)) ^ r) u v := by
  induction r generalizing u v with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    let M := transfer (localWeight F (positive a b))
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (shiftMask z)
        (fun k => (M ^ r) (shiftMask z u) k * M k (shiftMask z v))]
    apply sum_congr rfl
    intro k _
    unfold M
    rw [ih]
    exact congrArg ((transfer (localWeight F (positive a b)) ^ r) u k * ·)
      (by simpa [shiftMask, sub_eq_add_neg] using translation F (-z) k v)

theorem trace_shiftWindow (back : Bool) (r : ℕ) :
    (((shiftWindow A z).toggle back).op * transfer (localWeight w (positive a b)) ^ r).trace =
      ((A.toggle back).op * transfer (localWeight w (positive a b)) ^ r).trace := by
  let X := transfer (localWeight w (positive a b)) ^ r
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp (shiftMask z)
    (Matrix.diag (((shiftWindow A z).toggle back).op * X))]
  apply sum_congr rfl
  intro u _
  simp only [Matrix.diag_apply, Toggle.row]
  have hf : change (shiftWindow A z).m (shiftMask z u) = shiftMask z (change A.m u) := rfl
  simp only [Window.toggle, hf, shift_bit, X, translation_pow]

end
end IceEntropy.WindowTranslation
