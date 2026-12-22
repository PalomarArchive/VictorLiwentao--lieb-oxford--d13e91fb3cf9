import Solution
import Lean.Util.CollectAxioms

#print axioms ProofAtlas.Checkpoints.localization
#print axioms ProofAtlas.Checkpoints.momentEstimate
#print axioms ProofAtlas.Checkpoints.transfer
#print axioms ProofAtlas.Checkpoints.arrayWitness
#print axioms ProofAtlas.Checkpoints.particleCap
#print axioms ProofAtlas.Checkpoints.kernelSplit
#print axioms ProofAtlas.Checkpoints.kernelLayers
#print axioms ProofAtlas.Checkpoints.rounding
#print axioms ProofAtlas.Checkpoints.particleWitness
#print axioms ProofAtlas.Checkpoints.snapping
#print axioms ProofAtlas.Checkpoints.boundedEncoding
#print axioms ProofAtlas.Checkpoints.ballStep
#print axioms ProofAtlas.Checkpoints.liebOxford
#print axioms ProofAtlas.Checkpoints.effectiveSeries
#print axioms ProofAtlas.Checkpoints.particleReduction
#print axioms ProofAtlas.Checkpoints.fixedNumber
#print axioms ProofAtlas.Checkpoints.remainder
#print axioms ProofAtlas.Checkpoints.scanError
#print axioms ProofAtlas.Checkpoints.scanRegisters

-- Check all declarations by defining module, including private auxiliaries.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!
    if (`ProofAtlas).isPrefixOf mod || mod == `Solution || mod == `Challenge then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
  if count == 0 then throwError "Empty project audit"
  logInfo m!"Checked {count} project declarations"
