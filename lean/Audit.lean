import IceEntropy
import Lean

open Lean

/- Check the direction, physical patterns and absence of additional hypotheses
even if the library abbreviations change. -/
open IceEntropy IceEntropy.ThermodynamicLimit in
example : entropy PhysicalBoxes.ic < entropy PhysicalBoxes.ih := sIc_lt_sIh

open IceEntropy IceEntropy.ThermodynamicLimit in
example : Real.exp (entropy PhysicalBoxes.ic) < Real.exp (entropy PhysicalBoxes.ih) :=
  MolecularConstant.ic_lt_ih

/- Reject any nonstandard axiom in the local library. Module membership
also finds auxiliary lemmas, private declarations, and declarations
outside the main namespace. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut t : Nat := 0
  let mut modules : Nat := 0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in env.header.moduleNames do
    if (`IceEntropy).isPrefixOf name then
      modules := modules + 1
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`IceEntropy).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do throwError m!"Unexpected axiom {ax} in {name}"
    n := n+1
    if info.isTheorem then t := t+1
  if t == 0 then throwError "No local theorem declarations found"
  logInfo m!"Kernel axiom audit passed for {n} declarations ({t} theorem entries) in {modules} modules."
