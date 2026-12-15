module

public import IceEntropy.WordCore

/-! A finite strictly positive matrix has Perron data. Maximize the
subeigenvalue on the probability simplex. If a coordinate inequality
is strict, one multiplication spreads the slack to every coordinate. -/

@[expose] public section
namespace IceEntropy.PositivePerron
open Matrix Finset Set
noncomputable section

variable {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ}

private def admissible (A : Matrix n n ℝ) (r : ℝ) (x : n → ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, r * x i ≤ (A *ᵥ x) i

private theorem maximum (ha : ∀ i j, 0 < A i j) :
    ∃ r x, admissible A r x ∧ ∀ t y, admissible A t y → t ≤ r := by
  classical
  let K := {p : ℝ × (n → ℝ) | admissible A p.1 p.2}
  have hc : IsClosed K := by
    unfold K admissible
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_iInter fun i => isClosed_le (by fun_prop) ?_)))
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  have hk : IsCompact K := by
    apply ((isCompact_Icc (a := (0 : ℝ)) (b := ∑ i, ∑ j, A i j)).prod
      (isCompact_Icc (a := (0 : n → ℝ)) (b := (1 : n → ℝ)))).of_isClosed_subset hc
    rintro ⟨r,x⟩ ⟨hr,hx,h1,hineq⟩
    have hu : ∀ i, x i ≤ 1 := fun i => (Finset.single_le_sum
      (f := x) (fun j _ => hx j) (Finset.mem_univ i)).trans_eq h1
    refine ⟨⟨hr,?_⟩,hx,hu⟩
    calc
      r = ∑ i, r * x i := by rw [← Finset.mul_sum,h1,mul_one]
      _ ≤ ∑ i, (A *ᵥ x) i := Finset.sum_le_sum fun i _ => hineq i
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (ha i j).le (hu j)
  have hn : K.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty n›
    let x : n → ℝ := fun i => if i = j then 1 else 0
    have hx (i) : 0 ≤ x i := by unfold x; split <;> norm_num
    refine ⟨(0,x),le_rfl,hx,by simp [x],?_⟩
    intro i
    change 0 * x i ≤ (A *ᵥ x) i
    rw [zero_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha i k).le (hx k)
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn hn continuous_fst.continuousOn
  exact ⟨p.1,p.2,hp,fun t y hy => hm (show (t,y) ∈ K from hy)⟩

theorem right (ha : ∀ i j, 0 < A i j) :
    ∃ (r : ℝ) (x : n → ℝ), 0 < r ∧ (∀ i, 0 < x i) ∧ A *ᵥ x = r • x := by
  obtain ⟨r,x,⟨hr,hx,h1,hineq⟩,hmax⟩ := maximum ha
  let z := A *ᵥ x
  have hxpos : ∃ i, 0 < x i := by
    by_contra! hn
    have hn' : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    linarith
  obtain ⟨i0,hi0⟩ := hxpos
  have hz (i : n) : 0 < z i :=
    Finset.sum_pos' (fun j _ => mul_nonneg (ha i j).le (hx j))
      ⟨i0, Finset.mem_univ _,mul_pos (ha i i0) hi0⟩
  have eq : ∀ i, z i = r * x i := by
    by_contra! hn
    obtain ⟨k,hk⟩ := hn
    have lt (i : n) : r * z i < (A *ᵥ z) i := by
      calc
        r * z i = ∑ j, A i j * (r * x j) := by
          unfold z
          simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ < _ := Finset.sum_lt_sum
          (fun j _ => mul_le_mul_of_nonneg_left (hineq j) (ha i j).le)
          ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left ((hineq k).lt_of_ne (Ne.symm hk)) (ha i k)⟩
    obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ
      (fun i => (A *ᵥ z) i / z i) Finset.univ_nonempty
    let t := (A *ᵥ z) m / z m
    have ht : r < t := (lt_div_iff₀ (hz m)).mpr (lt m)
    let c := (∑ i, z i)⁻¹
    have hc : 0 < c := inv_pos.mpr (Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty)
    apply ht.not_ge
    apply hmax t (c • z)
    refine ⟨hr.trans ht.le,fun i => (mul_pos hc (hz i)).le,?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ (Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty).ne'
    · intro i
      have le : t * z i ≤ (A *ᵥ z) i := (le_div_iff₀ (hz i)).mp (hm i (Finset.mem_univ _))
      rw [Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left le hc.le
  have hpos (i) : 0 < r * x i := (eq i) ▸ hz i
  exact ⟨r,x,pos_of_mul_pos_left (hpos i0) (hx i0),
    fun i => pos_of_mul_pos_right (hpos i) hr, funext eq⟩

theorem exists_data (A : Matrix n n ℝ) (ha : ∀ i j, 0 < A i j) :
    Nonempty (IceWord.PerronData A) := by
  obtain ⟨r,x,hr,hx,he⟩ := right ha
  obtain ⟨t,y,_,hy,hf⟩ := right (A := Aᵀ) (fun i j => ha j i)
  rw [Matrix.mulVec_transpose] at hf
  have hp : 0 < y ⬝ᵥ x := Finset.sum_pos (fun i _ => mul_pos (hy i) (hx i)) Finset.univ_nonempty
  have same := Matrix.dotProduct_mulVec y A x
  rw [he,hf,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at same
  have et : r = t := mul_right_cancel₀ hp.ne' same
  subst t
  refine ⟨⟨r,x,(y ⬝ᵥ x)⁻¹ • y,hr,hx,fun i => mul_pos (inv_pos.mpr hp) (hy i),he,?_,?_⟩⟩
  · rw [Matrix.smul_vecMul,hf,smul_comm]
  · change ((y ⬝ᵥ x)⁻¹ • y) ⬝ᵥ x = 1
    rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hp.ne']

end
end IceEntropy.PositivePerron
