import IceEntropy.ScreenedPenalty

/-! Recovery of marked boxes at the physical ice point. -/

namespace IceEntropy.ScreenedRecovery

open Finset
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
variable (S : Finset W)

abbrev Rep (I : Type*) {W : Type*} (S : Finset W) := I → {t : Finset W // t ≠ S}
abbrev Eligible (r : Rep I S) := {i : I // (r i).val = ∅}

def collapse (hS : S ≠ ∅) (f : I → Finset W) : Rep I S :=
  fun i => if h : f i = S then ⟨∅, Ne.symm hS⟩ else ⟨f i, h⟩

def chosen (hS : S ≠ ∅) (f : I → Finset W) : Finset (Eligible S (collapse S hS f)) :=
  univ.filter fun i => f i.val = S

def restore (r : Rep I S) (d : Finset (Eligible S r)) (i : I) : Finset W :=
  if h : (r i).val = ∅ then (if ⟨i, h⟩ ∈ d then S else ∅) else (r i).val

omit [Fintype I] [Fintype W] in
@[simp] theorem restore_empty (r : Rep I S) : restore S r ∅ = fun i => (r i).val := by
  funext i
  by_cases h : (r i).val = ∅ <;> simp [restore, h]

omit [Fintype I] [Fintype W] in
theorem collapse_restore (hS : S ≠ ∅) (r : Rep I S) (d : Finset (Eligible S r)) :
    collapse S hS (restore S r d) = r := by
  funext i
  apply Subtype.ext
  by_cases h : (r i).val = ∅
  · by_cases hi : (⟨i, h⟩ : Eligible S r) ∈ d <;> simp [collapse, restore, h, hi, hS.symm]
  · simp [collapse, restore, h, (r i).property]

omit [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W] in
private theorem choices_ext {r r' : Rep I S} (hr : r = r')
    {a : Finset (Eligible S r)} {b : Finset (Eligible S r')}
    (hm : ∀ i j, i.val = j.val → (i ∈ a ↔ j ∈ b)) : HEq a b := by
  subst r'
  apply heq_of_eq
  exact Finset.ext fun i => hm i i rfl

omit [DecidableEq I] [Fintype W] in
@[simp] theorem mem_chosen (hS : S ≠ ∅) (f : I → Finset W)
    (i : Eligible S (collapse S hS f)) : i ∈ chosen S hS f ↔ f i.val = S := by
  simp [chosen]

/-- For disjoint copies of W the marks outside all copies are a separate,
unchanged parameter. Inside the boxes this equivalence acts on every bit. -/
def recoveryEquiv (hS : S ≠ ∅) :
    (Σ r : Rep I S, Finset (Eligible S r)) ≃ (I → Finset W) where
  toFun x := restore S x.1 x.2
  invFun f := ⟨collapse S hS f, chosen S hS f⟩
  right_inv f := by
    funext i
    change restore S (collapse S hS f) (chosen S hS f) i = f i
    unfold restore
    split
    · simp only [mem_chosen]
      split
      · rename_i h
        exact h.symm
      · rename_i h
        rename_i he
        simpa [collapse, h] using he.symm
    · rename_i he
      by_cases hs : f i = S
      · simp [collapse, hs] at he
      · simp [collapse, hs]
  left_inv := by
    rintro ⟨r, d⟩
    have hr := collapse_restore S hS r d
    apply Sigma.ext hr
    apply choices_ext S hr
    intro a b hv
    rw [mem_chosen, hv]
    simp [restore, b.property, hS.symm]

def hits (f : I → Finset W) : ℕ := (univ.filter fun i => f i = S).card

omit [Fintype W] in
theorem hits_restore (hS : S ≠ ∅) (r : Rep I S) (d : Finset (Eligible S r)) :
    hits S (restore S r d) = d.card := by
  have he : (univ.filter fun i => restore S r d i = S) = d.map (Function.Embedding.subtype _) := by
    ext i
    by_cases h : (r i).val = ∅
    · simp [restore, h, hS.symm, Finset.mem_map]
    · simp [restore, h, (r i).property, Finset.mem_map]
  simp [hits, he]

omit [Fintype I] [Fintype W] in
theorem restore_insert (r : Rep I S) (d : Finset (Eligible S r)) (i : Eligible S r) :
    restore S r (insert i d) = Function.update (restore S r d) i.val S := by
  funext j
  by_cases h : j = i.val
  · subst j
    simp [restore, i.property]
  · by_cases hj : (r j).val = ∅ <;> simp [restore, hj, Subtype.ext_iff, h]

/-- The local hypothesis compares fillings with every other box fixed. -/
def Odds (w : (I → Finset W) → ℝ) (q : ℝ) : Prop :=
  ∀ f i, f i = ∅ → w (Function.update f i S) = w f * q

omit [Fintype I] [Fintype W] in
theorem recovered_weight (w : (I → Finset W) → ℝ) {q : ℝ} (hw : Odds S w q)
    (r : Rep I S) (d : Finset (Eligible S r)) :
    w (restore S r d) = w (fun i => (r i).val) * q ^ d.card := by
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    rw [restore_insert, hw _ _ (by simp [restore, i.property, hi]), ih,
      card_insert_of_notMem hi, pow_succ, mul_assoc]

theorem collapse_sum (hS : S ≠ ∅) (w : (I → Finset W) → ℝ) {q : ℝ}
    (hw : Odds S w q) (t : ℝ) :
    (∑ f, w f * t ^ hits S f) =
      ∑ r : Rep I S, w (fun i => (r i).val) * (q*t+1) ^ Fintype.card (Eligible S r) := by
  classical
  rw [← (recoveryEquiv (I := I) S hS).sum_comp (fun f => w f * t ^ hits S f),
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  change (∑ d, w (restore S r d) * t ^ hits S (restore S r d)) = _
  simp_rw [recovered_weight S w hw, hits_restore S hS, mul_assoc, ← mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  simpa using Fintype.sum_pow_mul_eq_add_pow (Eligible S r) (q*t) (1 : ℝ)

/-- Both physical partition functions, including the exterior sum and
the common leading 2. Other patterns are retained bit for bit. -/
theorem physical_recovery {O : Type*} [Fintype O] (hS : S ≠ ∅)
    (h c : O → (I → Finset W) → ℝ)
    (hh : ∀ o, Odds S (h o) (1/32)) (hc : ∀ o, Odds S (c o) (1/64)) :
    (2 * ∑ o, ∑ f, h o f * (1/2 : ℝ) ^ hits S f =
      2 * ∑ o, ∑ r : Rep I S, h o (fun i => (r i).val) *
        (65/64 : ℝ) ^ Fintype.card (Eligible S r)) ∧
    (2 * ∑ o, ∑ f, c o f =
      2 * ∑ o, ∑ r : Rep I S, c o (fun i => (r i).val) *
        (65/64 : ℝ) ^ Fintype.card (Eligible S r)) := by
  constructor
  · simp_rw [collapse_sum S hS _ (hh _) (1/2)]
    norm_num
  · have each (o : O) := collapse_sum S hS _ (hc o) 1
    norm_num at each
    simp_rw [each]

/-- A volume-order upper bound on the cost of undoing the penalty.
The two sums here are exactly the two Ih applications of collapse_sum. -/
theorem undo_penalty_cost {R : Type*} [Fintype R] (a : R → ℝ) (k : R → ℕ)
    (m : ℕ) (ha : ∀ b, 0 ≤ a b) (hk : ∀ b, k b ≤ m) :
    (∑ b, a b * (33/32 : ℝ)^(k b)) ≤
      (66/65 : ℝ)^m * ∑ b, a b * (65/64 : ℝ)^(k b) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 66/65) (hk b)
  calc
    _ = (66/65 : ℝ)^(k b) * (a b * (65/64 : ℝ)^(k b)) := by
      rw [← mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_nonneg (ha b) (by positivity))

section IntegerObjects

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A site symbol represents the two local code bits, with zero the
monochromatic symbol. The choice of site code is a parameter. -/
def supported (code : Finset (V → Fin 4)) (b : Finset V) :=
  code.filter fun c => ∀ v, v ∉ b → c v = 0

/-- Index the eligible and ineligible boxes separately in the order of
the chosen finite box indexing. Each free complement bit is kept. -/
abbrev ObjectAt (code : Finset (V → Fin 4)) (b : Finset V) (m k : ℕ) :=
  ↥(supported code b) × (↥(univ \ b) → Bool) ×
    (Fin k → Fin 65) × (Fin (m-k) → Fin 64)

theorem object_multiplicity (code : Finset (V → Fin 4)) (b : Finset V) (m k : ℕ) :
    Fintype.card (ObjectAt code b m k) =
      65^k * 64^(m-k) * 2^(Fintype.card V - b.card) * (supported code b).card := by
  simp [ObjectAt]
  ring

/-- With the leading 2 in Z this is precisely the term after scaling
the partition function by 2^(N-1) 64^m on a nonempty physical graph. -/
theorem scaled_term (code : Finset (V → Fin 4)) (b : Finset V) {m k : ℕ} (hk : k ≤ m) :
    (2 : ℝ) ^ Fintype.card V * 64^m *
      ((supported code b).card / 2^b.card) * (65/64)^k =
      (Fintype.card (ObjectAt code b m k) : ℝ) := by
  rw [object_multiplicity]
  push_cast
  have hb := Finset.card_le_univ b
  calc
    _ = ((2 : ℝ) ^ (Fintype.card V - b.card) * 2^b.card) *
        (64^(m-k) * 64^k) * ((supported code b).card / 2^b.card) * (65/64)^k := by
          rw [← pow_add, Nat.sub_add_cancel hb, ← pow_add, Nat.sub_add_cancel hk]
    _ = _ := by rw [div_pow]; field_simp

end IntegerObjects

end IceEntropy.ScreenedRecovery
