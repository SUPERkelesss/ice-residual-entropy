module

public import IceEntropy.ParityPaths
public import IceEntropy.TorusGeometry

/-! A rectangular support remains connected even when it wraps around the torus. -/

@[expose] public section
namespace IceEntropy.RectangularPatch
open TorusGeometry ParityPaths Relation Finset
noncomputable section

def rect (a b l m : ℕ) : Finset (Q a b) :=
  ((range l) ×ˢ (range m)).image (fun p => (p.1, p.2) : ℕ × ℕ → Q a b)

theorem card_le (a b l m : ℕ) : (rect a b l m).card ≤ l * m := by
  unfold rect
  exact card_image_le.trans (by simp)

theorem card_eq {a b l m : ℕ} (hl : l ≤ a) (hm : m ≤ b) :
    (rect a b l m).card = l * m := by
  unfold rect
  rw [card_image_of_injOn]
  · simp
  · rintro ⟨i,j⟩ hij ⟨s,t⟩ hst h
    simp only [mem_coe, mem_product, mem_range] at hij hst
    have hx : (i : ZMod a) = s := congrArg Prod.fst h
    have hy : (j : ZMod b) = t := congrArg Prod.snd h
    apply Prod.ext
    · simpa only [ZMod.val_natCast_of_lt (hij.1.trans_le hl),
        ZMod.val_natCast_of_lt (hst.1.trans_le hl)] using congrArg ZMod.val hx
    · simpa only [ZMod.val_natCast_of_lt (hij.2.trans_le hm),
        ZMod.val_natCast_of_lt (hst.2.trans_le hm)] using congrArg ZMod.val hy

theorem connected (a b : ℕ) {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    Connected (positive a b) (rect a b l m) := by
  let p : ℕ → ℕ → Q a b := fun i j => (i,j)
  have mem {i j : ℕ} (hi : i < l) (hj : j < m) : p i j ∈ rect a b l m :=
    mem_image.mpr ⟨(i,j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, rfl⟩
  have base (q : Q a b) : positive a b 0 q = q := by
    change q + step a b 0 = q
    simp [step]
  have row (i : ℕ) (hi : i < l) :
      ReflTransGen (Adj (positive a b) (rect a b l m)) (p 0 0) (p i 0) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have h := Nat.lt_of_succ_lt hi
      refine (ih h).tail ⟨mem h hm, mem hi hm, _, mem h hm, 0, 1, base _, ?_⟩
      change p i 0 + step a b 1 = p (i+1) 0
      ext <;> simp [step,p]
  refine ⟨p 0 0, mem hl hm, ?_⟩
  intro q hq
  obtain ⟨⟨i,j⟩, hp, rfl⟩ := mem_image.mp hq
  clear hq
  simp only [mem_product, mem_range] at hp
  obtain ⟨hi,hj⟩ := hp
  change ReflTransGen _ _ (p i j)
  induction j with
  | zero => exact row i hi
  | succ j ih =>
    have h := Nat.lt_of_succ_lt hj
    refine (ih h).tail ⟨mem hi h, mem hi hj, _, mem hi h, 0, 2, base _, ?_⟩
    change p i j + step a b 2 = p i (j+1)
    ext <;> simp [step,p]

end
end IceEntropy.RectangularPatch
