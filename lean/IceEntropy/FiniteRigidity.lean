module

public import IceEntropy.WordBasis
public import IceEntropy.WordGain
public import IceEntropy.WordRates
public import IceEntropy.SeamSensitivity
public import IceEntropy.OpenWalsh
public import IceEntropy.RectangularPatch

/-!
Finite-window rigidity, without any infinite-volume free-boundary law.
Every word starts with a positive layer. The rest of the word can be
chosen anew at each fixed observation scale, before the large-torus
limit. The unweighted surroundings are allowed to couple the two sides.
-/

@[expose] public section
namespace IceEntropy.FiniteRigidity
open TorusGeometry TorusRates WordRates CutTransfer Filter Topology
noncomputable section

variable {a b : ℕ} [NeZero a] [NeZero b]

def cost (t ε : ℝ) (k : ℕ) :=
  t * (ε/2^k) - (((3:ℝ)^(2*k))^2+1/2)*t^2

def loss (v : List Bool) (r : ℕ) :=
  3*Real.log 2/(2*((r:ℝ)+1)*↑(true::v).length)

theorem compare (v : List Bool) (r k : ℕ) {T S : Finset (Q a b)}
    (hc : ParityPaths.Connected (positive a b) T) (hk : T.card ≤ k)
    (hst : S ⊆ T) (he : Even S.card) {ε t : ℝ}
    (hd : ε ≤ |diff (WordBasis.y (positive a b) v r) T S|)
    (ht : 0 < t) (htB : t*(3:ℝ)^(2*k) ≤ 1/2) (hg : 0 ≤ cost t ε k) :
    cubicRate (positive a b) (height v r) +
      cost t ε k / (2*(k:ℝ)^2*↑(true::v).length) ≤
      hexRate (positive a b) r + loss v r := by
  obtain ⟨c,_,h⟩ := WordBasis.relation (positive a b) v r
  have hp := block_pos (positive a b) v r
  obtain ⟨A,back,hT,hs⟩ := SeamSensitivity.of_diff hc hst he h hp
    (WordBasis.y_nonnegative _ _ _) hk hd
  have hne : T.Nonempty := by obtain ⟨o,ho,_⟩ := hc; exact ⟨o,ho⟩
  have hraw := WordGain.word_gain A v r k (ε/2^k) t back
    (hT.symm ▸ hne) (hT.symm ▸ hk) hp hs ht htB hg
  exact WordRates.normalize _ _ _ _ _ ((Finset.card_pos.mpr hne).trans_le hk) hraw

theorem mass_pos (v : List Bool) (r : ℕ) (T : Finset (Q a b)) :
    0 < mass (WordBasis.y (positive a b) v r) T := by
  obtain ⟨c,_,h⟩ := WordBasis.relation (positive a b) v r
  have hh := WordBasis.y_nonnegative (positive a b) v r
  exact (trace_pos h (block_pos _ _ _) hh).trans_le (mass_bound hh T)

abbrev Side (n : ℕ) := Q (n+1) (n+1)
abbrev SideMap (n : ℕ) := positive (n+1) (n+1)

def flow (v : List Bool) (n : ℕ) := WordBasis.y (SideMap n) v n

theorem loss_limit (v : List Bool) : Tendsto (loss v) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (3*Real.log 2 / (2*↑(true::v).length))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold loss
  rw [div_mul_div_comm,mul_one,mul_right_comm]

def Balanced (v : List Bool) (k : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ T : Finset (Side n), ParityPaths.Connected (SideMap n) T → T.card ≤ k →
    ∀ S ⊆ T, Even S.card → |diff (flow v n) T S| ≤ ε

theorem balanced (v : List Bool) {k : ℕ} (hk : 0 < k)
    {sc sh ε : ℝ} (heq : sh ≤ sc) (he : 0 < ε)
    (hc : Tendsto (fun n => cubicRate (SideMap n) (height v n)) atTop (𝓝 sc))
    (hh : Tendsto (fun n => hexRate (SideMap n) n) atTop (𝓝 sh)) :
    ∀ᶠ n in atTop, Balanced v k ε n := by
  obtain ⟨t,ht,htB,hg⟩ := SeamPressure.small_strength
    (by positivity : 0 < ε/2^k) (by positivity : (0:ℝ) ≤ 3^(2*k))
  change 0 < cost t ε k at hg
  have hl : 0 < (true::v).length := by simp
  let z := cost t ε k / (2*(k:ℝ)^2*↑(true::v).length)
  have hz : 0 < z := by unfold z; positivity
  have hlt := (hh.add (loss_limit v)).eventually_lt (hc.add_const z)
    (show sh + 0 < sc + z by linarith)
  filter_upwards [hlt] with n hn
  intro T hT hcard S hs hseven
  by_contra! h
  exact hn.not_ge (compare v n k hT hcard hs hseven h.le ht htB hg.le)

def disparity (v : List Bool) (n : ℕ) (T : Finset (Side n))
    (F : Layers.Mask (Side n) → ℝ) :=
  openSum (flow v n) T (fun x y => F x - F y) / mass (flow v n) T

/-- Uniform in the choice of bounded observable, support and window
position. Only the height of the repeated word and the transverse torus
tend to infinity here. -/
theorem tests (v : List Bool) {k : ℕ} (hk : 0 < k)
    {sc sh ε C : ℝ} (heq : sh ≤ sc) (he : 0 < ε) (hC : 0 < C)
    (hc : Tendsto (fun n => cubicRate (SideMap n) (height v n)) atTop (𝓝 sc))
    (hh : Tendsto (fun n => hexRate (SideMap n) n) atTop (𝓝 sh)) :
    ∀ᶠ n in atTop, ∀ T : Finset (Side n), ParityPaths.Connected (SideMap n) T →
      T.card ≤ k → ∀ F : Layers.Mask (Side n) → ℝ,
      (∀ x y, (∀ p ∈ T, x p = y p) → F x = F y) →
      (∀ x, |F x| ≤ C) → |disparity v n T F| ≤ ε := by
  have hp : 0 < ε / (2^k*C) := by positivity
  filter_upwards [balanced v hk heq hp hc hh] with n hn
  intro T hT hcard F hF hb
  apply (OpenWalsh.bound hF hb (mass_pos v n T) (WordBasis.flip _ _ _)
    hp.le (hn T hT hcard)).trans
  calc
    _ ≤ 2^k*C*(ε/(2^k*C)) := by gcongr; norm_num
    _ = ε := mul_div_cancel₀ _ (by positivity)

end
end IceEntropy.FiniteRigidity
