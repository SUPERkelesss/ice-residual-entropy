module

public import IceEntropy.PrismDrift

/-! Periodic limiting rows obtained from large-square upper bounds.
The top remains free. No uniqueness of an optimizing flow is used. -/

@[expose] public section
namespace IceEntropy.Prism
open Finset Filter Topology
open PairGraph (domain Tilt compact_domain)
open scoped BigOperators
noncomputable section

structure Torus (σ : ℕ → Bool) (H P : ℕ) (U : Rows) : Prop where
  ok : ∀ k p b, U k p b ∈ domain
  cycle : ∀ k, Cycle P (U k)
  hor : ∀ k < H, ∀ p (j : Fin 3), U k p false j.castSucc = U k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k, k+1 < H → ∀ p, U k p false 3 = U (k+1) p true 3

variable {H P m W : ℕ} {σ : ℕ → Bool} {A U : Rows}

theorem Torus.valid (h : Torus σ H P U) (W : ℕ) : Valid σ H W U :=
  ⟨fun _ _ _ _ _ => h.ok _ _ _,fun k hk p _ j _ => h.hor k hk p j,
    fun k hk p _ => h.ver k hk p⟩

open scoped Classical in
def secure (A : Rows) : Rows := fun k p b =>
  if A k p b ∈ domain then A k p b else fun _ => 1/2

theorem secure_mem (A : Rows) (k p b) : secure A k p b ∈ domain := by
  rw [secure]
  split
  · assumption
  · exact center_mem

theorem Valid.secure_eq (h : Valid σ H W A) {k p} (hk : k < H) (hp : p ∈ square W) (b) :
    secure A k p b = A k p b := ite_eq_left (h.ok k hk p hp b)

def foldRows (P m : ℕ) (A : Rows) : Rows := fun k p b =>
  𝔼 v ∈ belt m, A k (move P v p) b

theorem foldRows_apply (P m : ℕ) (A : Rows) (k p b j) :
    foldRows P m A k p b j = fold P m (fun x => A k x b j) p :=
  expect_apply _ _ _

theorem compact_rows (X : ℕ → Rows) (h : ∀ i k p b, X i k p b ∈ domain) :
    ∃ U : Rows, (∀ k p b, U k p b ∈ domain) ∧ ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ k p b, Tendsto (fun i => X (N i) k p b) atTop (𝓝 (U k p b)) := by
  let _ : CompactSpace ↥domain := isCompact_iff_compactSpace.mp compact_domain
  let f : ℕ → ℕ → Raw → Bool → ↥domain := fun i k p b => ⟨X i k p b,h i k p b⟩
  obtain ⟨u,N,mn,lim⟩ := CompactSpace.tendsto_subseq f
  refine ⟨fun k p b => (u k p b).val,fun k p b => (u k p b).property,N,mn,?_⟩
  exact fun k p b => (continuous_subtype_val.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim k) p) b)

theorem extract_sub {X : ℕ → Rows} (hp : 0 < P) {φ : ℕ → ℕ} (mon : StrictMono φ)
    (hx : ∀ᶠ m in atTop, Valid σ H (side m*P) (X m)) :
    ∃ (U : Rows) (N : ℕ → ℕ), Torus σ H P U ∧ StrictMono N ∧
      ∀ k < H, ∀ p b, Tendsto (fun i => foldRows P (φ (N i)) (X (φ (N i))) k p b)
        atTop (𝓝 (U k p b)) := by
  let Y := fun m => if m = 0 then secure (X m) else foldRows P m (secure (X m))
  have yin (m k p b) : Y m k p b ∈ domain := by
    unfold Y
    split
    · exact secure_mem _ _ _ _
    next e => exact mean_mem (belt_ne (Nat.pos_of_ne_zero e)) fun _ _ => secure_mem _ _ _ _
  obtain ⟨U,ok,n,mono,lim⟩ := compact_rows (Y ∘ φ) (fun i => yin (φ i))
  let N := φ ∘ n
  have grow : Tendsto N atTop atTop := (mon.comp mono).tendsto_atTop
  have lim' (k p b) :
      Tendsto (fun i => foldRows P (N i) (secure (X (N i))) k p b)
        atTop (𝓝 (U k p b)) := by
    refine (lim k p b).congr' ?_
    filter_upwards [grow.eventually (eventually_gt_atTop 0)] with i hi
    change Y (N i) _ _ _ = _
    simp [Y,hi.ne']
  have raw (k) (hk : k < H) (p b) :
      Tendsto (fun i => foldRows P (N i) (X (N i)) k p b)
        atTop (𝓝 (U k p b)) := by
    refine (lim' k p b).congr' ?_
    filter_upwards [grow.eventually hx,grow.eventually (moved hp p)] with i h m
    exact expect_congr rfl fun v hv => h.secure_eq hk (m v hv) b
  refine ⟨U,n,⟨ok,?_,?_,?_⟩,mono,raw⟩
  · intro k v p
    funext b j
    have cyc := cycle_limit (P := P) grow
      (fun i q => (secure_mem (X (N i)) k q b).1 j)
      (f := fun x => U k x b j) (fun q => by
        simpa only [foldRows_apply] using tendsto_pi_nhds.mp (lim' k q b) j)
    exact cyc v p
  · intro k hk p j
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp (raw k hk p false) j.castSucc)
      (tendsto_pi_nhds.mp (raw k hk (p+hop (σ k) j) true) j.castSucc) ?_
    filter_upwards [grow.eventually hx,grow.eventually (moved hp p),
      grow.eventually (moved hp (p+hop (σ k) j))] with i h x y
    simp only [foldRows,expect_apply]
    refine expect_congr rfl fun v hv => ?_
    rw [move_add]
    exact h.hor k hk _ (x v hv) j (by rw [← move_add]; exact y v hv)
  intro k hk p
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp (raw k (Nat.lt_of_succ_lt hk) p false) 3)
    (tendsto_pi_nhds.mp (raw (k+1) hk p true) 3) ?_
  filter_upwards [grow.eventually hx,grow.eventually (moved hp p)] with i h x
  simp only [foldRows,expect_apply]
  exact expect_congr rfl fun v hv => h.ver k hk _ (x v hv)

theorem extract {X : ℕ → Rows} (hp : 0 < P)
    (hx : ∀ᶠ m in atTop, Valid σ H (side m*P) (X m)) :
    ∃ (U : Rows) (N : ℕ → ℕ), Torus σ H P U ∧ StrictMono N ∧
      ∀ k < H, ∀ p b, Tendsto (fun i => foldRows P (N i) (X (N i)) k p b)
        atTop (𝓝 (U k p b)) :=
  extract_sub (X := X) (σ := σ) (H := H) (φ := id) hp strictMono_id hx

end
end IceEntropy.Prism
