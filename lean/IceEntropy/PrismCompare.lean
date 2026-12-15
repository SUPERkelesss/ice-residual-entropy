module

public import IceEntropy.PrismAction

/-! Consequence of hypothetical equal entropy rates expressed entirely
with fractional rows in a finite prism. The exterior size has already
been eliminated before any other limit is taken. -/

@[expose] public section
namespace IceEntropy.Prism
open Grid3 OpenRouting OpenSheets Layers FiniteRigidity Finset SurfaceBlocks Filter
open ThermodynamicLimit
noncomputable section
variable {H W d R T : ℕ} {σ τ : ℕ → Bool} {ε η : ℝ}

private theorem split_start (σ : ℕ → Bool) (hh : 0 < H) :
    ∃ x, startWord σ H = σ 0 :: x := by
  cases H with
  | zero => omega
  | succ H =>
    rw [startWord,List.ofFn_succ]
    exact ⟨_,rfl⟩

def expand (n : ℕ) (g : Raw → ℝ) (p : Side n) := g (p.1.val,p.2.val)

theorem reward_expand {n : ℕ} (hw : W ≤ n+1) (g : Raw → ℝ) (A : Rows) :
    reward W (expand n g ∘ reduce n) A = reward W g A := by
  refine sum_congr rfl fun p hp => ?_
  rw [Function.comp_apply,expand,raw_val hw hp]

private theorem frame_inward {x : List Bool} (hx : startWord σ H = σ 0 :: x)
    (b : Bool) (y : List Bool) {n : ℕ} (hw : W ≤ n+1) :
    Frame σ H W (order (SideMap n) (σ 0) (inward (σ 0) x b y n)) := by
  have len := congrArg List.length hx
  simp [startWord] at len
  refine frame_order hw ?_ ?_
  · simp [inward,turn]; omega
  refine ⟨turn (b::y) ++ repeats ((σ 0::x) ++ turn (b::y)) n,?_⟩
  rw [hx]
  simp [inward,List.append_assoc]

theorem two_frames (he : sIh ≤ sIc) (hh : 0 < H) (hw : 0 < W)
    (hp : σ 0 = true ∨ τ 0 = true) (g : Raw → ℝ) (hn : 0 < η) :
    ∃ (n u v : ℕ) (l : Fin (u+1) → Offsets (Side n)) (r : Fin (v+1) → Offsets (Side n)),
      Frame σ H W l ∧ Frame τ H W r ∧
      |face l W (expand n g) - face r W (expand n g)| ≤ η := by
  obtain ⟨x,hx⟩ := split_start σ hh
  obtain ⟨y,hy⟩ := split_start τ hh
  let M := ∑ p ∈ square W, |g p|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have q : ∀ᶠ n in atTop, ∀ f : Side n → ℝ,
      (∀ p ∈ SurfaceTests.patch n W W, |f p| ≤ M) →
      |moment (σ 0) (inward (σ 0) x (τ 0) y n) n W W f -
        moment (τ 0) (inward (τ 0) y (σ 0) x n) n W W f| ≤ η := by
    rcases hp with e|e
    · rw [e]
      exact equal_faces he hw hw x (τ 0) y hm hn
    rw [e]
    filter_upwards [equal_faces he hw hw y (σ 0) x hm hn] with n h
    intro f hf
    rw [abs_sub_comm]
    exact h f hf
  obtain ⟨n,hk,bound⟩ := ((eventually_ge_atTop W).and q).exists
  have room : W ≤ n+1 := by omega
  refine ⟨n,_,_,_,_,frame_inward hx (τ 0) y room,frame_inward hy (σ 0) x room,
    bound (expand n g) ?_⟩
  rw [patch_eq]
  intro p ha
  obtain ⟨a,ha1,rfl⟩ := mem_image.mp ha
  rw [expand,raw_val room ha1]
  exact single_le_sum (f := fun p => |g p|) (fun _ _ => abs_nonneg _) ha1

/-- The upper field works simultaneously for every lower test. -/
theorem compare (he : sIh ≤ sIc) (ht : 0 < T) (hr : 0 < R)
    (hd : 0 < d) (good : GoodSize d ε) (hs : Regular σ d) (htau : Regular τ d)
    (hp : σ 0 = true ∨ τ 0 = true) (g : Raw → ℝ) (hn : 0 < η) :
    ∃ A B, Valid σ (T*width d) (R*width d) A ∧ Averaged σ T R d A B ∧
      ∀ {X f}, Supported τ (T*width d) (R*width d) X → Earns τ T R d X f →
      reward (R*width d) g X - total (T*width d) (R*width d) f ≤
        reward (R*width d) g A - bill (T*width d) (R*width d) B +
        2 * volume (T*width d) (R*width d) * (rimFrac d+ε) + η := by
  obtain ⟨n,u,v,l,r,h,k,b⟩ := two_frames he (Nat.mul_pos ht (Nat.succ_pos (2*d)))
    (Nat.mul_pos hr (Nat.succ_pos (2*d))) hp g hn
  obtain ⟨A,B,ok,avg,z⟩ := h.upper hs ht hd good (expand n g)
  rw [reward_expand h.room] at z
  refine ⟨A,B,ok,avg,?_⟩
  intro X f hX hf
  have y := k.lower htau ht hd good (expand n g) hX hf
  rw [reward_expand k.room] at y
  linarith only [y,z,(abs_sub_le_iff.mp b).2]

end
end IceEntropy.Prism
