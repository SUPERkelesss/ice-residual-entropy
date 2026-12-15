module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

namespace IceEntropy.CapCone

abbrev Wiring := List (Nat × Nat)
abbrev Mixture := List (Nat × Wiring)

def cutVertices : Array Nat := #[1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8]

def bit (mask i : Nat) : Nat := (mask / 2 ^ i) % 2

def portCount (probe cut vertex : Nat) : Nat :=
  (if vertex < 5 then bit probe vertex else 0) +
    ((List.range 13).map (fun i =>
      if cutVertices[i]! = vertex then bit cut i else 0)).sum

def vertexWeight (degree : Nat) : Nat :=
  if degree = 0 ∨ degree = 4 then 3
  else if degree = 2 then 1 else 0

-- Vertices 0,...,8 are O,U,R,M,N,A,B,C,D.
def colorWeight (probe cut x : Nat) : Nat :=
  let s := portCount probe cut
  let ua := (x + s 5) % 2
  let uc := (ua + s 1) % 2
  let rc := (uc + s 7) % 2
  let rb := (rc + s 2) % 2
  let ob := (rb + s 6) % 2
  let md := s 3 % 2
  let nd := s 4 % 2
  let od := (md + nd + s 8) % 2
  ([s 0 + x + ob + od, s 1 + ua + uc, s 2 + rc + rb,
    s 3 + md, s 4 + nd, s 5 + x + ua, s 6 + rb + ob,
    s 7 + uc + rc, s 8 + od + md + nd].map vertexWeight).prod

def colorMasks (wiring : Wiring) : List Nat :=
  wiring.foldl (fun masks (i, j) =>
    masks ++ masks.map (fun mask => mask + 2 ^ i + 2 ^ j)) [0]

def count (wiring : Wiring) (marks : List Nat) : ℤ :=
  let probe := (marks.map (fun i => 2 ^ i)).sum
  ((colorMasks wiring).map (fun cut =>
    colorWeight probe cut 0 + colorWeight probe cut 1)).sum

def projection (wiring : Wiring) : Nat → ℤ :=
  let f := count wiring
  fun
  | 0 => f []
  | 1 => f [0, 1] + f [0, 2] - 2 * f [1, 2]
  | 2 => f [0, 3] + f [0, 4] - 2 * f [1, 2]
  | 3 => f [3, 4] - f [1, 2]
  | 4 => f [0, 1, 2, 3] + f [0, 1, 2, 4] - f [0, 2, 3, 4] - f [0, 1, 3, 4]
  | 5 => f [1, 2]
  | 6 => f [1, 4] + f [2, 3]
  | _ => f [1, 3] + f [2, 4]

def negative : Mixture :=
  [(13, [(10, 11)]),
   (33, [(6, 12), (7, 9)]),
   (6, [(2, 12), (3, 9), (6, 8)]),
   (4, [(0, 5), (2, 3), (4, 12)])]

def positive : Mixture :=
  [(118044950576, []),
   (9825944175, [(2, 12), (6, 7), (8, 9)]),
   (59583461400, [(2, 12), (6, 9), (7, 8)]),
   (6269015900, [(2, 12), (3, 5)]),
   (7635928534, [(2, 5), (3, 4)]),
   (1905533600, [(0, 5)]),
   (44147246400, [(0, 9), (1, 3), (2, 8)])]

def mix (mixture : Mixture) (component : Nat) : ℤ :=
  (mixture.map (fun (weight, wiring) => (weight : ℤ) * projection wiring component)).sum

set_option maxHeartbeats 10000000 in
/-- After reflection symmetrization, the three nearest-neighbor deviations
vanish and all three pair shells agree, while the four-point differences
have opposite signs. The comparison uses unnormalized integer counts. -/
theorem same_pairs_opposite_four_port_signs :
    (∀ k : Fin 3, mix negative (k.val + 1) = 0 ∧ mix positive (k.val + 1) = 0) ∧
    (∀ k : Fin 3, mix negative (k.val + 5) * mix positive 0 =
      mix positive (k.val + 5) * mix negative 0) ∧
    0 < mix negative 0 ∧ 0 < mix positive 0 ∧
    mix negative 4 < 0 ∧ 0 < mix positive 4 := by
  decide +kernel

end IceEntropy.CapCone
