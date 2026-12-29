import FiveSquares

/-!
Run with `lake env lean AxiomCheck.lean`. Compilation fails if a headline theorem uses
anything beyond the three standard axioms, in particular `sorryAx`.
-/

open FiveSquares

/-- info: 'FiveSquares.optimalPacking_isPacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms optimalPacking_isPacking

/-- info: 'FiveSquares.five_squares_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms five_squares_optimal

/-- info: 'FiveSquares.isLeast_side_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isLeast_side_five

/-- info: 'FiveSquares.five_squares_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms five_squares_unique

/-- info: 'FiveSquares.five_squares_unique_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms five_squares_unique_range

/-- info: 'FiveSquares.central_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms central_disk

/-- info: 'FiveSquares.central_disk_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms central_disk_sharp

/-- info: 'FiveSquares.pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_bound

/-- info: 'FiveSquares.key_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms key_inequality

/-- info: 'FiveSquares.distance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms distance_bound
