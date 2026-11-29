import IceEntropy.ScreenedRecovery

namespace IceEntropy.RecoveryObstruction

open Finset

/-! Coordinates are layer, V (as opposed to U), and coefficients of u,v.
Only a positive-to-negative interface of Ih is needed. The coordinates
on each side of the interface are the common site alignment. -/
abbrev Site := ℕ × Bool × ℤ × ℤ

private def directedBond (ih : Bool) (a b : Site) : Bool :=
  let (z, v, x, y) := a
  let (z', v', x', y') := b
  (z == z' && v && !v' &&
    ((x' == x && y' == y) || (x' == x+1 && y' == y) || (x' == x && y' == y+1))) ||
  (z == 0 && z' == 1 && v && v' == ih && x == x' && y == y')

/-- The lower three sites agree. The upper path is chosen to close the
cycle in Ih (original S) or in Ic (the second pocket). -/
private def sites (original : Bool) : Fin 6 → Site :=
  ![(0, false, 0, 0), (0, true, -1, 0),
    (if original then (1, true, -1, 0) else (1, false, -1, 0)),
    (if original then (1, false, 0, 0) else (1, true, -1, -1)),
    (if original then (1, true, 0, -1) else (1, false, 0, -1)), (0, true, 0, -1)]

abbrev Edge := Fin 6 × Fin 6
def bonds (ih original : Bool) : Finset Edge :=
  univ.filter fun (i,j) => i < j ∧
    (directedBond ih (sites original i) (sites original j) ||
      directedBond ih (sites original j) (sites original i))

def ringEdges : Finset Edge := {(0,1), (1,2), (2,3), (3,4), (4,5), (0,5)}
def treeEdges : Finset Edge := {(0,1), (0,5), (2,3), (3,4)}

theorem induced_bonds :
    bonds true true = ringEdges ∧ bonds false true = treeEdges ∧
    bonds false false = ringEdges ∧ bonds true false = treeEdges := by decide

def incident (f : Finset Edge) (v : Fin 6) := f.filter fun e => e.1 = v ∨ e.2 = v

/-- After choosing the zero lift on the connected empty collar, only the
internal edges are free. At an unmarked vertex even nonzero degree is
forbidden because at least one incident edge comes from the collar. -/
def evenFillings (edges : Finset Edge) : Finset (Finset Edge) :=
  edges.powerset.filter fun f => ∀ v, (incident f v).card % 2 = 0

theorem pocket_fillings :
    evenFillings ringEdges = {∅, ringEdges} ∧ evenFillings treeEdges = {∅} := by decide

def allowed (edges : Finset Edge) (marks : Finset (Fin 6)) : Finset (Finset Edge) :=
  (evenFillings edges).filter fun f => ∀ v, v ∉ marks → incident f v = ∅

theorem pocket_multiplicities (d : Finset (Fin 6)) :
    (allowed ringEdges d).card = (if d = univ then 2 else 1) ∧
    (allowed treeEdges d).card = 1 := by
  have cycle_inc (v : Fin 6) : incident ringEdges v ≠ ∅ := by fin_cases v <;> decide
  have h : (∀ v, v ∉ d → incident ringEdges v = ∅) ↔ d = univ := by
    constructor
    · intro hd
      exact eq_univ_of_forall fun v => by_contra fun hv => cycle_inc v (hd v hv)
    · rintro rfl
      simp
  have h0 : ∀ v, incident ∅ v = ∅ := by simp [incident]
  have hn : ringEdges ≠ ∅ := by decide
  have hn' := hn.symm
  by_cases hd : d = univ <;>
    simp [allowed, pocket_fillings.1, pocket_fillings.2, filter_insert, filter_singleton, h, h0, hd, hn']

def pocketCount (edges : Finset Edge) : ℕ :=
  ∑ d : Finset (Fin 6), 2^(6-d.card) * (allowed edges d).card

theorem zero_collar_counts : pocketCount (bonds false false) = 730 ∧
    pocketCount (bonds true false) = 729 := by
  have base : (∑ d : Finset (Fin 6), 2^(6-d.card)) = 729 := by
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin 6) (1 : ℕ) 2
  simp only [induced_bonds.2.2.1, induced_bonds.2.2.2, pocketCount,
    (pocket_multiplicities _).1, (pocket_multiplicities _).2, mul_one, base, and_true]
  have bump (d : Finset (Fin 6)) : 2^(6-d.card) * (if d = univ then 2 else 1) =
      2^(6-d.card) + (if d = univ then 1 else 0) := by
    by_cases h : d = univ <;> simp [h]
  simp_rw [bump]
  simp [sum_add_distrib, base]

/-- Even if the six sites meet screened boxes, freezing all other bits
can increase the common tag factor by at most (65/64)^6 relative to the
fully marked pocket. The cubic cycle still gives a uniform surplus. -/
theorem tagged_pocket_debt (g : Finset (Fin 6) → ℝ)
    (variation : ∀ d, g d ≤ (65/64 : ℝ)^6 * g univ) :
    (1 + (64/65 : ℝ)^6 / 729) * (∑ d, (2 : ℝ)^(6-d.card) * g d) ≤
      (∑ d, (2 : ℝ)^(6-d.card) * g d) + g univ := by
  have total : (∑ d : Finset (Fin 6), (2 : ℝ)^(6-d.card)) = 729 := by
    convert Fintype.sum_pow_mul_eq_add_pow (Fin 6) (1 : ℝ) 2 using 1 <;> norm_num
  have h := Finset.sum_le_sum (s := (univ : Finset (Finset (Fin 6))))
    (fun d _ => mul_le_mul_of_nonneg_left (variation d) (show 0 ≤ (2 : ℝ)^(6-d.card) by positivity))
  rw [← Finset.sum_mul, total] at h
  linarith

abbrev Mask := Finset (Fin 6)
def freeBits (d : Mask) : ℝ := 2^(6-d.card)
def extraCycle (d : Mask) : ℝ := if d = univ then 1 else 0
noncomputable def gainFactor : ℝ := 1 + (64/65 : ℝ)^6 / 729
noncomputable def tagRange : ℝ := (65/64 : ℝ)^6

/-- Sum over the first mark pattern, leaving the other pockets free. -/
def peel {n : ℕ} (w : Mask → ℝ) (g : (Fin (n+1) → Mask) → ℝ)
    (tail : Fin n → Mask) := ∑ d, w d * g (Fin.cons d tail)

def pocketSum (w : Mask → ℝ) : (n : ℕ) → ((Fin n → Mask) → ℝ) → ℝ
  | 0, g => g Fin.elim0
  | n+1, g => pocketSum w n (peel w g)

private theorem pocketSum_compare (w : Mask → ℝ) (hw : ∀ d, 0 ≤ w d)
    (n : ℕ) {a b : (Fin n → Mask) → ℝ} (s : ℝ) (h : ∀ x, s * a x ≤ b x) :
    s * pocketSum w n a ≤ pocketSum w n b := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    apply ih
    intro x
    simp only [peel, mul_sum]
    apply sum_le_sum
    intro d _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _) (hw _)

/-- The tag-variation assumption allows correlations among all pockets.
It only compares assignments that agree off a single pocket. -/
def BoundedTags {n : ℕ} (g : (Fin n → Mask) → ℝ) :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → y i = univ → g x ≤ tagRange * g y

private theorem peel_tags {n : ℕ} {g : (Fin (n+1) → Mask) → ℝ} (hg : BoundedTags g) :
    BoundedTags (peel freeBits g) := by
  intro i x y hxy hy
  simp only [peel, mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold freeBits; positivity)
  apply hg i.succ
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using hxy k
  · simpa using hy

/-- The restricted cubic/hexagonal ratio has an exponential lower
bound even after arbitrary redistribution of all interior patterns. -/
theorem repeated_pocket_debt (n : ℕ) (g : (Fin n → Mask) → ℝ) (hg : BoundedTags g) :
    gainFactor^n * pocketSum freeBits n g ≤
      pocketSum (fun d => freeBits d + extraCycle d) n g := by
  induction n with
  | zero => simp [pocketSum]
  | succ n ih =>
    let w := fun d => freeBits d + extraCycle d
    have hw (d : Mask) : 0 ≤ w d := by
      dsimp [w, freeBits, extraCycle]
      split <;> positivity
    have step (x : Fin n → Mask) : gainFactor * peel freeBits g x ≤ peel w g x := by
      have v (d : Mask) : g (Fin.cons d x) ≤ tagRange * g (Fin.cons univ x) := by
        apply hg 0
        · intro j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp
        · simp
      have one := tagged_pocket_debt (fun d => g (Fin.cons d x)) v
      simpa [gainFactor, peel, w, freeBits, extraCycle, add_mul, sum_add_distrib, ite_mul] using one
    have inner := ih (peel freeBits g) (peel_tags hg)
    change gainFactor^(n+1) * pocketSum freeBits n (peel freeBits g) ≤ pocketSum w n (peel w g)
    calc
      _ = gainFactor * (gainFactor^n * pocketSum freeBits n (peel freeBits g)) := by ring
      _ ≤ gainFactor * pocketSum w n (peel freeBits g) :=
        mul_le_mul_of_nonneg_left inner (by norm_num [gainFactor])
      _ ≤ _ := pocketSum_compare w hw n gainFactor step

/-- Since designated boxes are disjoint, every pocket site has at most
one owner. Outside the pockets all representative marks are fixed empty.
Use Option-valued labels so that the six images also cover unowned sites. -/
def emptyBoxes {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (owner : Fin n → Fin 6 → Option I) (x : Fin n → Mask) : Finset (Option I) :=
  (univ.image (some : I → Option I)).filter fun j =>
    ∀ i v, v ∈ x i → owner i v ≠ j

noncomputable def boxTags {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (owner : Fin n → Fin 6 → Option I) (x : Fin n → Mask) : ℝ :=
  (65/64 : ℝ) ^ (emptyBoxes owner x).card

theorem boxTags_bounded {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (owner : Fin n → Fin 6 → Option I) : BoundedTags (boxTags owner) := by
  intro i x y agree _
  let touched := univ.image (owner i)
  have sub : emptyBoxes owner x ⊆ emptyBoxes owner y ∪ touched := by
    intro j hj
    obtain ⟨known, free⟩ := mem_filter.mp hj
    by_cases ht : j ∈ touched
    · exact mem_union_right _ ht
    apply mem_union_left _ (mem_filter.mpr ⟨known, ?_⟩)
    intro a v hv
    by_cases ha : a = i
    · subst a
      exact fun eq => ht (mem_image.mpr ⟨v, mem_univ _, eq⟩)
    · exact free a v (agree a ha ▸ hv)
  have ht : touched.card ≤ 6 := by
    simpa [touched] using (card_image_le (f := owner i) (s := univ))
  have bound : (emptyBoxes owner x).card ≤ 6 + (emptyBoxes owner y).card := by
    have hu := card_union_le (emptyBoxes owner y) touched
    have hs := card_le_card sub
    omega
  simpa [boxTags, tagRange, pow_add] using
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 65/64) bound

theorem screened_pocket_obstruction {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (owner : Fin n → Fin 6 → Option I) :
    gainFactor^n * pocketSum freeBits n (boxTags owner) ≤
      pocketSum (fun d => freeBits d + extraCycle d) n (boxTags owner) :=
  repeated_pocket_debt n _ (boxTags_bounded owner)

/-- On a fixed transverse section an unbounded number of screened
boxes is incompatible with a fixed end label budget if the unpenalized
log-count difference per box tends to zero. All seam states are summed. -/
theorem fixed_section_debt (c h penalized : ℕ → ℝ) {gain : ℝ} (hg : 0 < gain)
    (rate : Filter.Tendsto (fun n : ℕ => (c n - h n) / n) Filter.atTop (nhds 0))
    (penalty : ∀ n : ℕ, (n : ℝ) * gain ≤ h n - penalized n) (budget : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, budget < c n - penalized n := by
  have near := rate.eventually (eventually_gt_nhds (show -(gain/2) < 0 by linarith))
  have large := (Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop) (budget / (gain/2))
  filter_upwards [near, large, Filter.eventually_gt_atTop (0 : ℕ)] with n hn hb hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
  have h₁ := (lt_div_iff₀ hn').1 hn
  have h₂ := (div_le_iff₀ (show 0 < gain/2 by linarith)).1 hb
  nlinarith [penalty n]

end IceEntropy.RecoveryObstruction
