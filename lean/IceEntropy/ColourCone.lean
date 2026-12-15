module

public import IceEntropy.PositiveExpansion
public import IceEntropy.LayerToggles

/-!
All entries of a sheet or strip, as functions of their two mask
arguments, are positive sums of binary characters. In particular,
pinning k chosen bits of a closed seam to zero costs at most 2^k.
-/

@[expose] public section
namespace IceEntropy.ColourCone
open ColorVertex PositiveExpansion Layers TracePaths Finset
noncomputable section
variable {Ω Q : Type*} [Bits Ω]

theorem pairing (a : Ω → Ports) (h : Lin a) (i j k l : Fin 4) :
    Cone (fun x => (pair (a x) i j k l : ℝ)) := by
  have hs (p q : Fin 4) : Cone (fun x => if a x p = a x q then 1 else 0) :=
    Cone.equal (a := fun x => a x p) (b := fun x => a x q)
      (fun x y => congrFun (h x y) p) (fun x y => congrFun (h x y) q)
  have hp : (fun x => (pair (a x) i j k l : ℝ)) =
      (fun x => (if a x i = a x j then (1:ℝ) else 0) *
        (if a x k = a x l then 1 else 0)) := by
    funext x
    by_cases h : a x i = a x j <;> simp [pair,h]
  rw [hp]
  exact (hs i j).mul (hs k l)

theorem vertex (a : Ω → Ports) (h : Lin a) : Cone (fun x => w (a x)) := by
  simp_rw [w_eq_pairings]
  exact ((pairing a h _ _ _ _).add (pairing a h _ _ _ _)).add (pairing a h _ _ _ _)

variable [Fintype Q] [DecidableEq Q]

def Good (X : Matrix (Mask Q) (Mask Q) ℝ) :=
  Cone (fun x : Mask Q × Mask Q => X x.1 x.2)

theorem sheet (d : Offsets Q) : Good (transfer (localWeight w d)) := by
  let a (q : Bool × Q) (x : (Mask Q × Mask Q) × Labels Q) :=
    LayerToggles.state d x.1.1 x.1.2 x.2 q
  have ha (q : Bool × Q) : Lin (a q) := by
    intro x y
    funext j
    rcases q with ⟨s,p⟩
    cases s <;> cases j using Fin.cases <;> rfl
  have h := Cone.prod univ (fun q x => w (a q x)) (fun q => vertex _ (ha q))
  unfold Good
  simp only [transfer,Matrix.of_apply,LayerToggles.factored]
  exact h.marginal

theorem Good.mul {X Y : Matrix (Mask Q) (Mask Q) ℝ} (hx : Good X) (hy : Good Y) :
    Good (X*Y) := by
  let l (z : (Mask Q × Mask Q) × Mask Q) := (z.1.1,z.2)
  let r (z : (Mask Q × Mask Q) × Mask Q) := (z.2,z.1.2)
  unfold Good at *
  have H := (hx.comp (u := l) (fun _ _ => rfl)).mul (hy.comp (u := r) (fun _ _ => rfl))
  simp only [Matrix.mul_apply]
  exact H.marginal

omit [DecidableEq Q] in
theorem identity : Good (1 : Matrix (Mask Q) (Mask Q) ℝ) := by
  have h (i : Q) : Cone (fun z : Mask Q × Mask Q =>
      if z.1 i = z.2 i then 1 else 0) :=
    Cone.equal (a := fun z : Mask Q × Mask Q => z.1 i) (b := fun z : Mask Q × Mask Q => z.2 i)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have p := Cone.prod univ _ h
  unfold Good
  simpa [Matrix.one_apply,prod_boole,funext_iff] using p

theorem Good.pow {X : Matrix (Mask Q) (Mask Q) ℝ} (hx : Good X) (r : ℕ) :
    Good (X ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact identity
  | succ r ih => rw [pow_succ]; exact ih.mul hx

def pinned (X : Matrix (Mask Q) (Mask Q) ℝ) (T : Finset Q) :=
  ∑ u, if ∀ p ∈ T, u p = false then X u u else 0

theorem Good.pinned_le {X : Matrix (Mask Q) (Mask Q) ℝ} (hx : Good X) (T : Finset Q) :
    X.trace ≤ 2 ^ T.card * pinned X T := by
  unfold Good at hx
  have h := hx.comp (u := fun u => (u,u)) (fun _ _ => rfl)
  simpa only [pinned, Matrix.trace, Matrix.diag_apply] using
    Cone.pins T (fun p (u : Mask Q) => u p) (fun _ _ _ => rfl) h

theorem price (d : Offsets Q) (r : ℕ) (T : Finset Q) :
    LocalTrace.total (localWeight w d) r ≤ 2 ^ T.card *
      pinned (transfer (localWeight w d) ^ r) T :=
  ((sheet d).pow r).pinned_le T

end
end IceEntropy.ColourCone
