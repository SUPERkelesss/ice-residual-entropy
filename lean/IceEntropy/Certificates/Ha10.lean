import IceEntropy.RecoveryObstruction

namespace Ha10

open IceEntropy.RecoveryObstruction Filter
open scoped Topology

/-- Layer 0 or 1, species V or U, and the actual (mod 2, mod 3) coordinates. -/
private abbrev Site := Bool × Bool × Fin 2 × Fin 3

private def pocket : Fin 6 → Site :=
  ![(false,false,0,0), (false,true,1,0), (true,true,1,0),
    (true,false,0,0), (true,true,1,2), (false,true,1,2)]

/-- Horizontal offsets (0,0), (1,0), (1,1). Only the positive seam can
meet two sites of this pocket in a period of four or more layers. -/
private def forward (ih : Bool) (a b : Site) : Bool :=
  let (z,v,x,y) := a
  let (t,w,r,s) := b
  (z == t && v && !w &&
    ((r == x && s == y) || (r == x+1 && s == y) || (r == x+1 && s == y+1))) ||
    (!z && t && v && w == ih && r == x && s == y)

def sectionEdges (ih : Bool) : Finset Edge :=
  Finset.univ.filter fun (i,j) => i < j ∧
    (forward ih (pocket i) (pocket j) || forward ih (pocket j) (pocket i))

theorem sectionEdges_exact :
    sectionEdges true = ringEdges ∧ sectionEdges false = treeEdges := by decide

/-- Scaled raw partition sums, summed over every mark pattern in the pocket. -/
theorem sectionCounts :
    pocketCount (sectionEdges true) = 730 ∧ pocketCount (sectionEdges false) = 729 := by
  simpa only [sectionEdges_exact.1, sectionEdges_exact.2, induced_bonds.2.2.1,
    induced_bonds.2.2.2] using zero_collar_counts

theorem geometryArithmetic : 2*2*3*4-6 = (42 : ℕ) := by decide

/-- wallH,wallC are restricted, unnormalized masses. Only their ratio is
required: common powers of 2 and the global two lifts cancel. -/
theorem releaseLog (n : ℕ) (h c wallH wallC : ℝ)
    (hp : 0 < h) (cp : 0 < c) (whp : 0 < wallH) (wcp : 0 < wallC)
    (pockets : wallH / wallC = (730/729 : ℝ)^n) :
    Real.log ((wallC/c)/(wallH/h)) =
      Real.log (h/c) - n * Real.log (730/729 : ℝ) := by
  have ratio : (wallC/c)/(wallH/h) = (h/c)/(wallH/wallC) := by field_simp
  rw [ratio, pockets, Real.log_div (div_pos hp cp).ne'
    (pow_ne_zero _ (by norm_num)), Real.log_pow]

/-- The physical closed-cylinder equal-rate certificate and the finite
connected-wall factorization are the two inputs for this limit. -/
theorem releaseRate (freeRatio wallCorrection : ℕ → ℝ)
    (equalRate : Tendsto (fun n : ℕ => Real.log (freeRatio n) / n) atTop (𝓝 0))
    (finiteLog : ∀ n : ℕ, Real.log (wallCorrection n) =
      Real.log (freeRatio n) - n * Real.log (730/729 : ℝ)) :
    Tendsto (fun n : ℕ => Real.log (wallCorrection n) / n)
      atTop (𝓝 (-Real.log (730/729 : ℝ))) := by
  have h := equalRate.sub_const (Real.log (730/729 : ℝ))
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [finiteLog]
  field_simp

theorem releaseRatePerWallVertex (wallCorrection : ℕ → ℝ)
    (rate : Tendsto (fun n : ℕ => Real.log (wallCorrection n) / n)
      atTop (𝓝 (-Real.log (730/729 : ℝ)))) :
    Tendsto (fun n : ℕ => Real.log (wallCorrection n) / (42*n))
      atTop (𝓝 (-Real.log (730/729 : ℝ) / 42)) := by
  simpa only [div_div, mul_comm (42 : ℝ)] using rate.div_const 42

/-- More than 32 millionths of log loss per wall site. -/
theorem lossPerWallVertex : (32 : ℝ)/1000000 < Real.log (730/729 : ℝ) / 42 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 730/729)
  norm_num at h
  linarith

/-- Straight wall y=2. In one horizontal layer, cell q=2*y+x.
Bits 0..3 choose the same-cell bonds, 4..7 the displaced bonds in
the same row, and 8..9 the diagonal bonds from row 0 to row 1. -/
private def bit (m i : ℕ) := (m / 2^i) % 2
private abbrev Table := Array (Array ℕ)
private def straightLayer : Table := Id.run do
  let mut t := Array.replicate 16 (Array.replicate 16 0)
  for m in [:1024] do
    let mut a := 0
    let mut b := 0
    let mut weight := 1
    for q in [:4] do
      let x := q % 2
      let y := q / 2
      let alt := 2*y + (1-x)
      let u := bit m q + bit m (4+alt) + (if y = 1 then bit m (8+(1-x)) else 0)
      let v := bit m q + bit m (4+q) + (if y = 0 then bit m (8+x) else 0)
      a := a + u%2 * 2^q
      b := b + v%2 * 2^q
      for d in [u,v] do
        if d = 0 || d = 3 then weight := 3 * weight
    let row := t[a]!
    t := t.set! a (row.set! b (row[b]! + weight))
  return t

private def mulVec (t : Table) (transpose : Bool) (v : Array ℕ) : Array ℕ :=
  (Array.range 16).map fun i =>
    (List.range 16).foldl (fun acc j =>
      acc + (if transpose then (t[j]!)[i]! else (t[i]!)[j]!) * v[j]!) 0

private def parity (i : ℕ) := (bit i 0 + bit i 1 + bit i 2 + bit i 3) % 2
private def straightTests : Bool := Id.run do
  let t := straightLayer
  let mut c := Array.replicate 16 1
  let mut h := Array.replicate 16 1
  for _ in [:12] do
    c := mulVec t false (mulVec t false c)
    h := mulVec t true (mulVec t false h)
  let cn := mulVec t false (mulVec t false c)
  let hn := mulVec t true (mulVec t false h)
  return (List.range 16).all fun i =>
    (0 < c.getD i 0) && (0 < h.getD i 0) && (cn.getD i 0 ≤ 48270331 * c.getD i 0) &&
    (parity i != 0 || (48313856 * h.getD i 0 ≤ hn.getD i 0)) &&
    (List.range 16).all (fun j => ((t.getD i #[]).getD j 0 != 0) == (parity i == parity j))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 30000 in
/-- Independent integer enumeration and coordinatewise Collatz tests. -/
theorem straightColumnTests : straightTests = true := by decide +kernel

/-- Here h,c are the two-layer longitudinal growth factors. Both parities
enter the Ic upper bound; the Ih even block suffices for its lower bound.
Perron comparison to the checked vectors is used in the accompanying proof. -/
theorem straightLoss (h c : ℝ) (hc : 0 < c) (lo : 48313856 ≤ h) (hi : c ≤ 48270331) :
    (112 : ℝ)/1000000 < Real.log (h/c)/8 := by
  have ratio : (10009 : ℝ) / 10000 < h/c := (lt_div_iff₀ hc).2 (by linarith)
  have hr := Real.log_le_log (by norm_num : (0 : ℝ) < 10009/10000) ratio.le
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10009/10000)
  norm_num at hl
  linarith

/-- The closed pinned transfer contributes rate g per two layers.
Eight empty-mark sites per two layers give the denominator of the loss. -/
theorem straightRate (free pinned correction : ℕ → ℝ) {g : ℝ}
    (few : Tendsto free atTop (𝓝 0)) (pin : Tendsto pinned atTop (𝓝 g))
    (physical : ∀ n, correction n = (free n - pinned n) / 8) :
    Tendsto correction atTop (𝓝 (-g/8)) := by
  simpa only [zero_sub, ← physical] using (few.sub pin).div_const 8

end Ha10
