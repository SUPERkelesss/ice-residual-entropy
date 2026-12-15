module

public import IceEntropy.Layers
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
The open colour/arrow conjugacy. The factor on a cut mask is left
unnormalized. Internal labels are contracted before the faces, so the
phases of the two sublattices cancel exactly, including on mixed words.
-/

@[expose] public section
namespace IceEntropy.FourierSheet
open ColorVertex FourierVertex Layers TracePaths Finset Matrix
noncomputable section

variable {Q : Type*}

def splitPorts : Mask Q × Labels Q ≃ (Q → Ports) where
  toFun p := bundle p.1 p.2
  invFun x := (fun p => x p 0, fun p j => x p j.succ)
  left_inv x := by
    apply Prod.ext
    · funext p; simp
    · funext p j; simp
  right_inv x := by
    funext p j
    cases j using Fin.cases <;> simp

variable [Fintype Q]

def face (Q : Type*) [Fintype Q] (s : Bool) : Matrix (Mask Q) (Mask Q) ℂ :=
  Matrix.of fun u x => ∏ p, phase s (x p) (u p)

def interior (Q : Type*) [Fintype Q] (s : Bool) : Matrix (Labels Q) (Labels Q) ℂ :=
  Matrix.of fun a b => ∏ p, ∏ i, phase s (b p i) (a p i)

def half (F : Ports → ℝ) (e : Equiv.Perm (Labels Q)) :
    Matrix (Mask Q) (Labels Q) ℂ :=
  Matrix.of fun u a => (ClosedIce.weight F (bundle u (e a)) : ℂ)

theorem split_wave (s : Bool) (u x : Mask Q) (a b : Labels Q) :
    ClosedIce.wave s (bundle x b) (bundle u a) =
      face Q s u x * interior Q s a b := by
  simp only [ClosedIce.wave, Fin.prod_univ_succ, bundle_zero, bundle_succ,
    face, interior, Matrix.of_apply, prod_mul_distrib]

theorem cross_invariant (d : Offsets Q) (s : Bool) (a b : Labels Q) :
    interior Q s (cross d a) (cross d b) = interior Q s a b := by
  unfold interior
  simp only [Matrix.of_apply, cross, Equiv.coe_fn_mk]
  rw [prod_comm, prod_comm (s := univ) (t := (univ : Finset (Fin 3)))
      (f := fun p i => phase s (b p i) (a p i))]
  exact prod_congr rfl fun i _ => Equiv.prod_comp (d i).symm
    (fun p => phase s (b p i) (a p i))

variable [DecidableEq Q]

theorem change_basis (s : Bool) (e : Equiv.Perm (Labels Q))
    (he : ∀ a b, interior Q s (e a) (e b) = interior Q s a b) :
    ((2:ℂ)^Fintype.card Q) • half w e =
      face Q s * half ice e * (interior Q s)ᵀ := by
  ext u a
  have h := ClosedIce.transform s (bundle u (e a))
  rw [← Equiv.sum_comp splitPorts, Fintype.sum_prod_type] at h
  rw [Matrix.smul_apply, smul_eq_mul]
  refine h.symm.trans ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun b _ => ?_
  change (ClosedIce.weight ice (bundle x (e b)) : ℂ) *
      ClosedIce.wave s (bundle x (e b)) (bundle u (e a)) =
    face Q s u x * (ClosedIce.weight ice (bundle x (e b)) : ℂ) * interior Q s a b
  rw [split_wave,he]; ring

theorem inside_wire :
    (interior Q true)ᵀ * interior Q false =
      (((2 : ℂ)^3)^Fintype.card Q) • (1 : Matrix (Labels Q) (Labels Q) ℂ) := by
  ext a b
  have k (p : Q) :
      (∑ c : Fin 3 → Bool, ∏ i, phase true (a p i) (c i) * phase false (b p i) (c i)) =
        if a p = b p then (2 : ℂ)^3 else 0 := by
    rw [← Fintype.prod_sum (fun i c => phase true (a p i) c * phase false (b p i) c)]
    simp_rw [wire]
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, interior, Matrix.of_apply,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p (c : Fin 3 → Bool) =>
    ∏ i, phase true (a p i) (c i) * phase false (b p i) (c i))]
  simp_rw [k]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff, Matrix.one_apply, mul_ite]

theorem face_wire : (face Q false)ᵀ * face Q true =
    ((2 : ℂ)^Fintype.card Q) • (1 : Matrix (Mask Q) (Mask Q) ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, face, Matrix.of_apply, ← prod_mul_distrib]
  simp_rw [mul_comm (phase false _ _) (phase true _ _)]
  rw [← Fintype.prod_sum (fun i c => phase true (y i) c * phase false (x i) c)]
  simp_rw [wire]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff,Matrix.one_apply,mul_ite, eq_comm]

def lift (X : Matrix (Mask Q) (Mask Q) ℝ) : Matrix (Mask Q) (Mask Q) ℂ :=
  Complex.ofRealHom.mapMatrix X

theorem factors (F : Ports → ℝ) (d : Offsets Q) :
    lift (transfer (localWeight F d)) = half F (cross d) * (half F (Equiv.refl _))ᵀ := by
  ext u v
  change ((∑ a, localWeight F d u v a : ℝ) : ℂ) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, half, Matrix.of_apply,
    Equiv.refl_apply,localWeight,Complex.ofReal_sum,Complex.ofReal_mul]

def Rel (X Y : Matrix (Mask Q) (Mask Q) ℝ) (c : ℂ) : Prop :=
  lift X = c • (face Q true * lift Y * (face Q false)ᵀ)

theorem sheet (d : Offsets Q) :
    Rel (transfer (localWeight w d)) (transfer (localWeight ice d)) (2^Fintype.card Q) := by
  let n := Fintype.card Q
  let t := (2:ℂ)^n
  have ht : t ≠ 0 := pow_ne_zero _ two_ne_zero
  have h0 := change_basis false (Equiv.refl (Labels Q)) (fun _ _ => rfl)
  have h1 := change_basis true (cross d) (cross_invariant d _)
  unfold Rel
  rw [factors,factors]
  apply smul_right_injective _ (mul_ne_zero ht ht)
  dsimp only
  rw [← smul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.transpose_smul]
  unfold t n
  rw [h1,h0,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (interior Q true)ᵀ, inside_wire]
  rw [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,smul_smul]
  have hp : ((2:ℂ)^3)^Fintype.card Q =
      2^Fintype.card Q * (2^Fintype.card Q * 2^Fintype.card Q) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  simp only [hp, Matrix.mul_assoc,mul_assoc]


theorem Rel.mul {X Y W Z : Matrix (Mask Q) (Mask Q) ℝ} {a b : ℂ}
    (h : Rel X Y a) (g : Rel W Z b) :
    Rel (X*W) (Y*Z) (a*(b*2^Fintype.card Q)) := by
  have comp (S T : Matrix (Mask Q) (Mask Q) ℝ) : lift (S*T) = lift S * lift T :=
    map_mul _ _ _
  unfold Rel at *
  rw [comp,comp,h,g,Matrix.smul_mul,Matrix.mul_smul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (face Q false)ᵀ,
    ← Matrix.mul_assoc (face Q false)ᵀ,face_wire]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul,
    mul_assoc]

theorem Rel.positive_power {X Y : Matrix (Mask Q) (Mask Q) ℝ} {a : ℂ}
    (h : Rel X Y a) (ha : a ≠ 0) (r : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ Rel (X^(r+1)) (Y^(r+1)) c := by
  induction r with
  | zero => exact ⟨a,ha,by simpa⟩
  | succ r ih =>
    obtain ⟨c,hc,e⟩ := ih
    rw [pow_succ _ (r+1),pow_succ Y (r+1)]
    exact ⟨_,mul_ne_zero hc (mul_ne_zero ha (pow_ne_zero _ two_ne_zero)),e.mul h⟩

end
end IceEntropy.FourierSheet
