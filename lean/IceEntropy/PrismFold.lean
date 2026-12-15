module

public import IceEntropy.PrismCompact

/-! The period averaging commutes with the raw tile averages. Thus
the upper cost passes to the limit on the original closed domain. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology OpenRouting
open PairGraph (Tilt domain vol entropy entropy_continuous)
open scoped BigOperators
noncomputable section

variable {m T R d H P : ℕ} {σ : ℕ → Bool}
  {A : Rows} {B : ℕ → Raw → Tilt}

theorem has_average (σ : ℕ → Bool) (T R d : ℕ) (A : Rows) :
    ∃ B, Averaged σ T R d A B := by
  exact spread σ (fun i j =>
    (∑ y : Tile d, A (level i y) (pos σ i y) false j) / vol d) d

def foldMeans (P m : ℕ) (B : ℕ → Raw → Tilt) (k : ℕ) (p : Raw) :=
  𝔼 v ∈ belt m, B k (move P v p)

theorem Averaged.folded (a : Averaged σ T (side m*R) d A B) :
    Averaged σ T R d (foldRows (R*width d) m A) (foldMeans (R*width d) m B) := by
  intro i x
  have t (v) (hv : v ∈ belt m) : B (level i x) (move (R*width d) v (pos σ i x)) =
      𝔼 y : Tile d, A (level i y) (move (R*width d) v (pos σ i y)) false := by
    obtain ⟨j,hj⟩ := repeat_tile (d := d) σ i hv
    simpa only [(hj _).1,(hj _).2] using a.mean j x
  rw [foldMeans,expect_congr rfl t,expect_comm]
  funext j
  simp only [foldRows,expect_apply]
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_coe,vol]

theorem charge_limit {f : ℕ → Tilt} {a : Tilt} (ha : a ∈ domain)
    (h : Tendsto f atTop (𝓝 a)) (mem : ∀ᶠ i in atTop, f i ∈ domain) :
    Tendsto (fun i => charge (f i)) atTop (𝓝 (charge a)) :=
  tendsto_const_nhds.sub ((entropy_continuous a ha).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h,mem⟩))

def penalty (B : ℕ → Raw → Tilt) := fun k p => charge (B k p)

theorem Averaged.limit {X : ℕ → Rows} {Y : ℕ → ℕ → Raw → Tilt}
    (ok : Valid σ (T*width d) (R*width d) A) (avg : Averaged σ T R d A B)
    (ok' : ∀ᶠ m in atTop, Valid σ (T*width d) (R*width d) (X m))
    (avg' : ∀ᶠ m in atTop, Averaged σ T R d (X m) (Y m))
    (lim : ∀ k < T*width d, ∀ p b, Tendsto (fun m => X m k p b) atTop (𝓝 (A k p b))) :
    Tendsto (fun m => bill (T*width d) (R*width d) (Y m)) atTop
      (𝓝 (bill (T*width d) (R*width d) B)) := by
  simp only [bill,total_tiles σ T R d]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun x _ =>
    charge_limit (avg.mem ok (level_lt i x) (pos_mem σ i x)) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro j
    rw [avg i x]
    have s := (tendsto_finsetSum (univ : Finset (Tile d)) fun y _ =>
      tendsto_pi_nhds.mp (lim _ (level_lt i y) (pos σ i y) false) j).div_const (vol d)
    refine s.congr' ?_
    filter_upwards [avg'] with m e
    rw [e i x]
  filter_upwards [avg',ok'] with m a h
  exact a.mem h (level_lt i x) (pos_mem σ i x)

theorem Valid.folded (ok : Valid σ H (side m*P) A) (hm : 0 < m) :
    Valid σ H P (foldRows P m A) := by
  have mem {p} (hp : p ∈ square P) {v} (hv : v ∈ belt m) :
      move P v p ∈ square (side m*P) :=
    core_sub _ _ _ (mem_core.mpr ⟨v,hv,p,hp,rfl⟩)
  constructor
  · exact fun k hk p hp b => mean_mem (belt_ne hm) fun v hv => ok.ok k hk _ (mem hp hv) b
  · intro k hk p hp j hq
    simp only [foldRows,expect_apply]
    refine expect_congr rfl fun v hv => ?_
    rw [move_add]
    exact ok.hor k hk _ (mem hp hv) j (by rw [← move_add]; exact mem hq hv)
  intro k hk p hp
  simp only [foldRows,expect_apply]
  exact expect_congr rfl fun v hv => ok.ver k hk _ (mem hp hv)

theorem reward_limit {X : ℕ → Rows} (hh : 0 < H)
    (lim : ∀ k < H, ∀ p b, Tendsto (fun m => X m k p b) atTop (𝓝 (A k p b)))
    (P : ℕ) (g : Raw → ℝ) :
    Tendsto (fun m => reward P g (X m)) atTop (𝓝 (reward P g A)) :=
  tendsto_finsetSum _ fun p _ =>
    ((tendsto_pi_nhds.mp (lim 0 hh p true) 3).sub_const (1/2)).const_mul (g p)

end
end IceEntropy.Prism
