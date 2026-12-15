import Mathlib

namespace Ha6

/-! Multiply the mark weight by 2 per site. A nonzero site must be marked. -/
def cost (nonzero marked : Bool) : ℚ :=
  if marked then 1 else if nonzero then 0 else 2

def total (nonzero : Bool) : ℚ := if nonzero then 1 else 3

theorem eliminateMarks {V : Type*} [Fintype V] [DecidableEq V] (u : V → Bool) :
    (∑ b : V → Bool, ∏ v, cost (u v) (b v)) = ∏ v, total (u v) := by
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro v _
  cases h : u v <;> norm_num [cost, total, Fintype.sum_bool, h]

/-- A whole box with its single specified mark pattern halved.  The
ratio at each site is 0 or 1 on forced sites and 1/3 or 2/3 elsewhere. -/
theorem screenedBox {V : Type*} [Fintype V] [DecidableEq V] (u s : V → Bool) :
    (∑ b : V → Bool, (∏ v, cost (u v) (b v)) * (if b = s then 1/2 else 1)) =
    (∏ v, total (u v)) * (1 - (∏ v, cost (u v) (s v) / total (u v)) / 2) := by
  let w (b : V → Bool) := ∏ v, cost (u v) (b v)
  have term (b : V → Bool) : w b * (if b = s then 1/2 else 1) =
      w b - (if b = s then w s / 2 else 0) := by
    by_cases h : b = s <;> simp [h]
    ring
  have nonzero : (∏ v, total (u v)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    cases h : u v <;> norm_num [total, h]
  change (∑ b, w b * _) = _
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.prod_div_distrib]
  simp [w, eliminateMarks]
  field_simp

/-! Independent two-layer count. Within each layer index cells by x+2y
after translating x,y into {0,1}. Bits 0..3 give same-cell horizontal
bonds, 4..5 the +x bonds in rows 0..1, 6..7 the +y bonds in columns 0..1.
Every even filling assigns these bits exactly once; the parity of the three
horizontal bits fixes its fourth (vertical) bit. -/
def bit (m i : ℕ) : ℕ := (m / 2^i) % 2

def layer (m activeV : ℕ) (seamOnV : Bool) : Option (ℕ × ℕ) := Id.run do
  let mut seam := 0
  let mut weight := 1
  for q in [:4] do
    let x := q % 2
    let y := q / 2
    let u := bit m q + (if x = 1 then bit m (4+y) else 0)
                      + (if y = 1 then bit m (6+x) else 0)
    let v := bit m q + (if x = 0 then bit m (4+y) else 0)
                      + (if y = 0 then bit m (6+x) else 0)
                      + (if q = activeV then 1 else 0)
    if (if seamOnV then u else v) % 2 ≠ 0 then return none
    seam := seam + ((if seamOnV then v else u) % 2) * 2^q
    for d in [u,v] do
      if d = 0 || d = 3 then weight := weight * 3
  return some (seam, weight)

def blockCount (ih : Bool) : ℕ := Id.run do
  let bottom := (List.range 256).filterMap (fun m => layer m 3 true)
  let top := (List.range 256).filterMap (fun m => layer m 1 ih)
  let mut count := 0
  for (a, w) in bottom do
    for (b, t) in top do
      if a = b then count := count + w*t
  return count

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem nonzeroCut : blockCount true = 1185120 ∧ blockCount false = 1853280 := by
  decide +kernel

end Ha6
