import Thresholds
import Replay

/-! Standalone transitive checks. All reported proof dependencies must
be present. The headline theorem uses no executable certificate test. -/
open Lean
set_option format.width 300
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`Hull, `Sorted, `Cells, `Execute, `Mixture, `Ballots, `Game, `Profile, `Prices, `Payoff, `Replay, `Single, `Root, `Triangle, `Value, `Strategies, `Orders, `Saddle, `Whole, `OffTriangle, `ThreeNames, `FirstResponse, `ActiveMass, `FullTail, `FullThree, `KeptRanks, `KeepPayoff, `FullBallot, `PrefixBound, `OmittedCases, `TailMass, `ReportedRows, `FourBallot, `InsertSigns, `InsertPrices, `InsertTriple, `InsertRanks, `InsertOut, `InsertInside, `Insertion, `FourGuarantee, `FrontThree, `LongBallots, `ExtendedOrders, `SharpFormats, `ThreeGap, `Voters, `SparseRows, `ProgramRule, `EarlyGaps, `Thresholds]
  let targets : List (Name × List Name) := [
    (``FourRanks.localize_full, [``FourRanks.choose_kept, ``FourRanks.three_interior, ``FourRanks.normalized_three]),
    (``FourRanks.localize_four, [``FourRanks.choose_kept, ``FourRanks.exclude_omitted, ``FourRanks.close_case, ``FourRanks.normalized_three]),
    (``FourRanks.Core.Insert.three_pairs, [``FourRanks.Core.Insert.Hom.firstA, ``FourRanks.Core.Insert.Hom.firstB, ``FourRanks.Core.Insert.Hom.firstC]),
    (``FourRanks.Core.Insert.prepare, [``FourRanks.Core.Insert.sorted_starts, ``FourRanks.Core.maximum, ``FourRanks.Core.ratios]),
    (``FourRanks.Core.Insert.Ready.insertion, [``FourRanks.Core.Insert.Ready.charge, ``FourRanks.Core.Insert.Ready.combine, ``FourRanks.Core.Insert.Ready.row]),
    (``FourRanks.Core.Insert.insertion_lemma, [``FourRanks.Core.Insert.prepare, ``FourRanks.Core.Insert.Ready.insertion, ``FourRanks.Core.Insert.restore]),
    (``FourRanks.Core.Insert.answer, [``FourRanks.scale_exists, ``FourRanks.localize_full, ``FourRanks.localize_four, ``FourRanks.Core.Insert.second]),
    (``FourRanks.Core.Insert.guarantee, [``FourRanks.Core.Insert.answer, ``FourRanks.profile_program, ``FourRanks.finite_game, ``FourRanks.gain_upper]),
    (``FourRanks.Core.Insert.same_counts, [``FourRanks.Core.Insert.transfer, ``FourRanks.Core.Insert.Front.price, ``FourRanks.Core.Insert.bounds_iff, ``FourRanks.Core.Insert.level_unit]),
    (``FourRanks.Core.three_names, [``FourRanks.Core.sharp_witness, ``FourRanks.integer_ballots, ``FourRanks.Core.upper_three]),
    (``FourRanks.Core.Insert.sharp_formats, [``FourRanks.Core.three_names, ``FourRanks.Core.Insert.guarantee, ``FourRanks.Core.Insert.erase, ``FourRanks.Core.Insert.same_counts, ``FourRanks.Core.Insert.extend_front, ``FourRanks.Core.Insert.extend_prefix]),
    (``FourRanks.Core.Insert.Gap.value, [``FourRanks.Core.Insert.Gap.lower, ``FourRanks.Core.Insert.Gap.cost, ``FourRanks.Core.Insert.Gap.charge]),
    (``FourRanks.Core.Insert.Gap.separation, [``FourRanks.Core.Insert.Gap.value, ``FourRanks.Core.Insert.Gap.legal, ``FourRanks.Core.Insert.sharp_prefix]),
    (``FourRanks.Core.Insert.sharp_electorates, [``FourRanks.Core.Insert.sharp_formats, ``FourRanks.Core.Insert.Gap.separation, ``FourRanks.Core.Insert.copies_sum]),
    (``FourRanks.Core.Insert.uniform_thresholds, [``FourRanks.Core.Insert.sharp_electorates, ``FourRanks.Core.Insert.second, ``FourRanks.Core.Insert.same_counts, ``FourRanks.Core.Insert.copies_sum, ``FourRanks.localize_full, ``FourRanks.localize_four, ``FourRanks.Core.unique_root, ``FourRanks.Core.Insert.Gap.value, ``FourRanks.Core.Insert.Hom.firstA, ``FourRanks.Core.Insert.Hom.firstB, ``FourRanks.Core.Insert.Hom.firstC]),
    (``FourRanks.Core.Insert.Program.optimum, [``FourRanks.profile_program, ``FourRanks.Core.Insert.Program.identity, ``FourRanks.Core.Insert.Program.formula]),
    (``FourRanks.Core.Insert.Program.rule, [``FourRanks.Core.Insert.Program.formula, ``FourRanks.Core.Insert.Program.identity, ``FourRanks.Core.Insert.guarantee, ``FourRanks.Core.Insert.level_unit]),
    (``FourRanks.Cells.payoff, [``FourRanks.Cells.payoff_from_check, ``FourRanks.Cells.check_iff, ``FourRanks.price_entry])]
  for (root, requirements) in targets do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected primitive {ax}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless modules.contains mod do continue
      count := count + 1
      let c ← getConstInfo n
      for dep in c.getUsedConstantsAsSet do
        todo := dep :: todo
    for n in requirements do
      unless seen.contains n do throwError "{root} missing expected dependency {n}"
    if root != ``FourRanks.Cells.payoff then
      for name in [``FourRanks.Cells.payoff, ``FourRanks.Cells.verify, ``Audit.replay] do
        if seen.contains name then throwError "unexpected certificate dependency for {root}"
    logInfo m!"checked {count} project declarations for {root}, axioms {axs}"

