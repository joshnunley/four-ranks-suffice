import Paper

/-! Which computations each statement of the paper relies on.

Six groups of theorems are proved by evaluating a finite test in Lean's kernel.
Everything else is an ordinary proof, apart from tables of a few cases that the
kernel also evaluates. The list below names the groups used by each statement in
Paper. Lean recomputes the groups from the proofs and stops if a list is wrong,
if a statement uses other axioms than the three standard ones, or if the
external evaluator of the older hull certificate is imported. -/
open Lean FourRanks

/-- The nine polytopes for three reported places. The tests are stated by Certified in PlaceCost. -/
def hulls : List Name := [``Three.hull1_ok,``Three.hull2_ok,``Three.hull3_ok,``Three.hull4_ok,
  ``Three.hull5_ok,``Three.hull6_ok,``Three.hull7_ok,``Three.hull8_ok,``Three.hull9_ok]

/-- The 2,600 cases for four voters. Each test is stated by Fits in FourVoterCheck. -/
def fourVoters : List Name := [``FourVoters.sorted_check]

/-- Rounding for 27 to 255 voters. The test is Close in SmallCheck. -/
def rounding : List Name := [``close_check]

/-- The gap estimate for 35 to 255 voters. The test is Closer in SmallCheck. -/
def gap : List Name := [``closer_check]

/-- The integer problem for whole voters with three places. The test is Settled in WholeCount. -/
def box : List Name := [``Three.box_check]

/-- The table for 3 to 100 voters. The test is Row.Good in TableRow. -/
def rows : List Name := [``Table.good1,``Table.good2,``Table.good3,``Table.good4,``Table.good5,``Table.good6]

def groups : List (String × List Name) :=
  [("hulls",hulls),("fourVoters",fourVoters),("rounding",rounding),("gap",gap),("box",box),("rows",rows)]

def statements : List (Name × List String) := [
  (``Paper.thm_sharp,["hulls","fourVoters","rounding","gap"]),
  (``Paper.thm_sharp_unit,[]),
  (``Paper.strict_gaps,[]),
  (``Paper.eq_regret,[]),
  (``Paper.eq_regret_prefix,[]),
  (``Paper.prop_game,[]),
  (``Paper.algorithm_one,[]),
  (``Paper.more_places,[]),
  (``Paper.hundred,[]),
  (``Paper.ten,[]),
  (``Paper.three_can_cost_more,[]),
  (``Paper.lem_single,[]),
  (``Paper.lem_core,[]),
  (``Paper.lem_root,[]),
  (``Paper.displayed_decimals,[]),
  (``Paper.not_attained,[]),
  (``Paper.prop_round,["rounding"]),
  (``Paper.eq_first,[]),
  (``Paper.lem_loc,[]),
  (``Paper.lem_outside,[]),
  (``Paper.thm_structure,[]),
  (``Paper.eq_freq,[]),
  (``Paper.all_rankings,[]),
  (``Paper.thm_stab,[]),
  (``Paper.thm_stab_converse,[]),
  (``Paper.attaining_profiles,[]),
  (``Paper.large_electorates,["fourVoters","rounding"]),
  (``Paper.cor_finite,[]),
  (``Paper.finite_formula,[]),
  (``Paper.integer_profiles,[]),
  (``Paper.table_values,["fourVoters","rows"]),
  (``Paper.small_electorates,["fourVoters"]),
  (``Paper.four_voter_gap,["fourVoters"]),
  (``Paper.lem_finitegap,["gap"]),
  (``Paper.worst_truncations,["gap"]),
  (``Paper.thm_short,["hulls"]),
  (``Paper.first_choices,[]),
  (``Paper.lem_three_names,["hulls"]),
  (``Paper.lem_three,["hulls"]),
  (``Paper.thm_three,["hulls"]),
  (``Paper.thm_three_near,["hulls"]),
  (``Paper.root_scale,[]),
  (``Paper.thm_threefinite_zero,["hulls"]),
  (``Paper.thm_threefinite,["hulls","box"])]

set_option format.width 300
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- a module that belongs to none of these libraries is part of this project
  let libraries := [`Init,`Std,`Lean,`Mathlib,`Batteries,`Aesop,`Qq,`ProofWidgets,`ImportGraph,
    `LeanSearchClient,`Plausible]
  let standard := [``propext,``Classical.choice,``Quot.sound]
  for m in [`Payoff,`Replay] do
    if env.header.moduleNames.contains m then throwError "the external evaluator {m} is imported"
  let mut used : NameMap (List Name) := {}
  for (root,expected) in statements do
    for ax in ← collectAxioms root do
      unless standard.contains ax do throwError "{root} uses {ax}, which is not one of the standard axioms"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      let some i := env.getModuleIdxFor? n | continue
      if libraries.contains env.header.moduleNames[i]!.getRoot then continue
      seen := seen.insert n
      let deps ← match used.find? n with
        | some l => pure l
        | none =>
          let l := (← getConstInfo n).getUsedConstantsAsSet.toList
          used := used.insert n l
          pure l
      todo := deps ++ todo
    let found := (groups.filter fun g => g.2.any seen.contains).map (·.1)
    unless found == expected do throwError "{root} uses the computations [{", ".intercalate found}]"
    logInfo m!"{root} uses {seen.toList.length} project declarations, standard axioms, computations [{", ".intercalate found}]"
