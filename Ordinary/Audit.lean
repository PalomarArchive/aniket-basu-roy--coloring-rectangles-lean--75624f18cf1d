module

public import ColoringRectangles

@[expose] public section

open ColoringRectangles
#print axioms Layer.layerTransfer
#print axioms Layer.layerBound
#print axioms Layer.layerColoring
#print axioms Layer.rightCorner
#print axioms Layer.weightedMarkDepth
#print axioms Layer.queryLabels
#print axioms Credit.creditBoundAtMaximum
#print axioms Charge.denominators
#print axioms Charge.peak_fraction
#print axioms Charge.charge_le_peak
#print axioms Charge.charge_bound
#print axioms Charge.peak_attained
#print axioms Rounds.witnessStrict
#print axioms Rounds.coarserWindow
#print axioms Rounds.contraction
#print axioms Rounds.totalColors
#print axioms Rounds.below9973
#print axioms Potential.potentialStep

-- Witness search, geometric transfer, and the two grid scales.
#print axioms Witness.labelsExist
#print axioms Witness.initialExist
#print axioms Witness.strict
#print axioms Witness.witnessBound
#print axioms Witness.twoWitnessesOutside
#print axioms Witness.cellDepth
#print axioms Witness.paletteDepth
#print axioms Witness.palette
#print axioms Geometry.retainedTransfer
#print axioms Geometry.verticalFiber
#print axioms Geometry.horizontalFiber
#print axioms Geometry.nonproperDiagonal
#print axioms Window.parent
#print axioms Window.oneNew
#print axioms Promotion.doubleCount
#print axioms Promotion.partition
#print axioms Promotion.fourBound
#print axioms Promotion.eightBound
#print axioms Promotion.stationary
#print axioms Promotion.promote
#print axioms Promotion.twoRefinements
#print axioms WitnessBridge.localFromFamily
#print axioms WitnessBridge.treeFromTests
#print axioms CellBridge.single
#print axioms Execution.hitIff
#print axioms Execution.schedule
#print axioms Assignment.complete
#print axioms Assignment.existsSchedule
#print axioms Palette.nonneg
#print axioms Palette.paletteDepth
#print axioms Palette.palette

-- Classification, the unrestricted numerical bound, and the full row.
#print axioms Geometry.chargeBound
#print axioms Geometry.exactSplit
#print axioms Corners.bound
#print axioms Charge.scaledPeriod
#print axioms Charge.scaledResidue
#print axioms Charge.unrestrictedPeak
#print axioms Charge.unrestricted
#print axioms Row.classify
#print axioms Row.retained
#print axioms Row.allowance
#print axioms Lemma12.tree
#print axioms Lemma12.allowance
#print axioms Lemma12.totalCharge
#print axioms Lemma12.row
#print axioms Bridge.lemma12
#print axioms Bridge.data

-- Existential partition and the allocation argument.
#print axioms Pricing.coarea
#print axioms Pricing.balanced_ranks
#print axioms Pricing.exists_prices
#print axioms Pricing.split_exact
#print axioms Pricing.bisect_exact
#print axioms Ordinary.geometric_starters
#print axioms Ordinary.leaf_of_invariant
#print axioms Traversal.solve
#print axioms Traversal.finish_round
#print axioms Traversal.round
#print axioms Ordinary.Round.residual_depth
#print axioms Ordinary.greedy
#print axioms Ordinary.ordinary
#print axioms Ranking.depth_iff
#print axioms Ranking.meet_iff
#print axioms Compression.graph
#print axioms Compression.helly
#print axioms Compression.depth_iff
#print axioms buildRounds
#print axioms gridColoring
#print axioms ordinaryColoring
#print axioms fewerThan9973

-- Inspect the actual conclusions as well as the foundational assumptions.
set_option pp.funBinderTypes true
#check Bridge.lemma12
#check ordinaryColoring
#check fewerThan9973
