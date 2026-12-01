import PLTR
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let results := #[``PLTR.Online.energyFromMachine_bound,
    ``PLTR.Online.known_horizon_peak, ``PLTR.Online.machine_of_energy,
    ``PLTR.Online.constant_competitive_iff, ``PLTR.Online.generalMachine_bound,
    ``PLTR.Online.generalEnergy_serves, ``PLTR.Online.generalEnergy_compatible,
    ``PLTR.Online.WindowSplit.split_force, ``PLTR.Online.WindowSplit.split_cut_bound, ``PLTR.Online.generalEnergy_min_bound, ``PLTR.Online.finitePeakOracle_eq_optimumPeak,
    ``PLTR.Online.execute_finiteDoublingPolicy, ``PLTR.OfflineBlockEnergy.trace_overhead,
    ``PLTR.OfflineSubsetSum.soundness_of_slots, ``PLTR.OfflineSubsetSum.completeness]
  for decl in results do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun a => !([ ``propext, ``Classical.choice, ``Quot.sound ].contains a)
    unless extra.isEmpty do
      throwError "{decl} uses unexpected axioms {extra}"
    logInfo m!"{decl} checked"
