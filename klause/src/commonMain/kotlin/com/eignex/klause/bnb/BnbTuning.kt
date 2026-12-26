package com.eignex.klause.bnb

// Every heuristic tuning constant of the branch-and-bound engine, its spatial search, and its linear authority
// traversal, gathered in one immutable struct carried on `BnbConfig` and `SpatialBnbConfig`. Binary64 facts and
// tolerance-coupled margins remain in `BnbMargins.kt` and `BnbLinearMargins.kt`.
internal data class BnbTuning(
    // Root cut rounds: under aggressive emphasis, separation stops after aggressiveRootCutRounds and search
    // continues with the cuts already added; exceeding rootCutSliceFraction of the remaining slice ends root
    // cut separation early and starts branching.
    val aggressiveRootCutRounds: Int = 10,
    val rootCutSliceFraction: Double = 0.4,
    // Rounding dives on fractional LP points: run at every node up to roundingHeuristicFullDepth, and below that
    // only every roundingHeuristicCadence-th fractional point; skipped nodes proceed directly to branching.
    val roundingHeuristicFullDepth: Int = 4,
    val roundingHeuristicCadence: Long = 8L,
    // Gain per unit of fraction assumed while no branching has been observed; affects only initial candidate
    // ordering.
    val defaultPseudocost: Double = 1.0,
    // Pseudocost branching: the least gain a side scores (fixed-node MIP A/B over 1e-8..1e-4, 3 seeds, tied
    // verdicts, objectives and nodes); clamps smaller gains so a zero side does not collapse the product.
    val pseudocostScoreFloor: Double = 1e-6,
    // Retired rows at which the node LP is compacted on the next backtrack pop.
    val nodeLpCompactRetiredRows: Int = 32,
    // Per-query yielding simplex allowance for numerical spatial-B&B node LPs and OBBT probes:
    // caps pivots at `spatialNodeLpPivotFactor * (m + numVars) + spatialNodeLpPivotBase` and
    // numerical/singular restarts at `spatialNodeLpMaxRestarts` (0 leaves a side unbounded).
    // The 50*(m + numVars) + 200 pivot budget scales linearly with relaxation size well above
    // typical spatial node solves (~60 pivots on 500-variable QPs) while bounding degenerate
    // cycling; 4 restarts bounds singular/numerical recovery loops (which otherwise spin through
    // dozens of singular refactorizations per pass on `qplib/QPLIB_3337`). Exceeding either yields
    // splittable nodes to fallback (retaining any dual-feasible stopped bound and splitting the
    // node box); unsplittable leaves escalate to an unbounded solve funded by the containing budget
    // before being declared unresolved.
    val spatialNodeLpPivotFactor: Int = 50,
    val spatialNodeLpPivotBase: Int = 200,
    val spatialNodeLpMaxRestarts: Int = 4,
    // Bits of the widest exact number the spatial search puts in the LP; wider cuts, guarded rows, and
    // tightened bounds are omitted from the node LP, keeping a weaker but sound relaxation.
    val spatialMaxLpBits: Int = 4096,
    // Exact spatial dyadic rounding: transcendental cut anchors above spatialExactCutAnchorMaxBits and FBBT
    // bounds above spatialExactBoundMaxBits are rounded onto a 2^-spatialExactRoundingBits grid (anchors
    // clamped to the box, bounds widened outward), preserving soundness while bounding rational growth.
    val spatialExactCutAnchorMaxBits: Int = 32,
    val spatialExactBoundMaxBits: Int = 64,
    val spatialExactRoundingBits: Int = 32,
    // Spatial propagation steps per run, in numerical and in exact mode; exceeding stops the FBBT worklist
    // early and returns the bounds tightened so far, deferring further narrowing to child nodes.
    val spatialMaxPropagationSteps: Int = 4096,
    val spatialMaxExactPropagationSteps: Int = 128,
    // Spatial propagation keeps a bound only when it moves by more than this share of its size (smaller moves
    // are ignored without re-enqueuing, except when leaving zero or collapsing to a point or empty box):
    // fixed-node MINLP/QFNRA A/B (2 seeds) showed 1e-9 strictly beats both 1e-11 and 1e-6 on objective quality
    // (`alan`), while `spatialMinExactImprovement` tied verdicts and objectives across 1e-6..1e-2.
    val spatialMinImprovement: Double = 1e-9,
    val spatialMinExactImprovement: Double = 1e-4,
    // Spatial point polish: polishMaxRounds caps Newton rounds (returning the point reached so far or null if
    // no round improved, falling back to other repairs or branching); polishMaxIterations caps CG iterations
    // per round (using the accumulated step); a round leaving more than polishRequiredDecrease of the prior
    // residual stops early; polishGradientDecrease ends CG early once relative gradient norm drops below it
    // (fixed-node MINLP/QFNRA A/B over 1e-10..1e-6, 2 seeds, tied verdicts and objectives);
    // polishInitialEntries and polishInitialRows are initial buffer capacities that double on growth;
    // polishEntriesPerCharge sets the entries charged as one unit of work.
    val polishMaxRounds: Int = 12,
    val polishMaxIterations: Int = 200,
    val polishRequiredDecrease: Double = 0.5,
    val polishGradientDecrease: Double = 1e-8,
    val polishInitialEntries: Int = 32,
    val polishInitialRows: Int = 16,
    val polishEntriesPerCharge: Int = 16,
    // A guard within the integrality tolerance of its value relaxes its row by the coefficient times that
    // tolerance; exceeding maxGuardCoefficient emits a dedicated slack column instead of big-M terms.
    val maxGuardCoefficient: Long = 10_000L,
    // Exact linear compact frontier refutations: exceeding frontierRefutationMaxEntries evicts the oldest entry
    // in FIFO order; exceeding frontierRefutationMaxWork skips further caching, verification, and lookups while
    // exact search continues; exceeding frontierRefutationMaxVerifySteps or frontierRefutationMaxVerifyPolls
    // aborts verification and drops that refutation without caching; exceeding compactRefutationMaxDepth or
    // compactRefutationMaxVisited skips extracting a compact refutation from that derivation.
    val frontierRefutationMaxEntries: Int = 32,
    val frontierRefutationMaxWork: Long = 160_000L,
    val frontierRefutationMaxVerifySteps: Int = 4096,
    val frontierRefutationMaxVerifyPolls: Long = 4096L,
    val compactRefutationMaxDepth: Int = 32,
    val compactRefutationMaxVisited: Int = 128,
) {
    init {
        require(aggressiveRootCutRounds >= 0) { "aggressiveRootCutRounds must be >= 0" }
        require(rootCutSliceFraction.isFinite() && rootCutSliceFraction > 0.0 && rootCutSliceFraction <= 1.0) {
            "rootCutSliceFraction must be in (0, 1]"
        }
        require(roundingHeuristicFullDepth >= 0) { "roundingHeuristicFullDepth must be >= 0" }
        require(roundingHeuristicCadence > 0L) { "roundingHeuristicCadence must be > 0" }
        require(defaultPseudocost.isFinite() && defaultPseudocost > 0.0) { "defaultPseudocost must be > 0" }
        require(pseudocostScoreFloor.isFinite() && pseudocostScoreFloor > 0.0) { "pseudocostScoreFloor must be > 0" }
        require(nodeLpCompactRetiredRows > 0) { "nodeLpCompactRetiredRows must be > 0" }
        require(spatialNodeLpPivotFactor >= 0) { "spatialNodeLpPivotFactor must be >= 0" }
        require(spatialNodeLpPivotBase >= 0) { "spatialNodeLpPivotBase must be >= 0" }
        require(spatialNodeLpMaxRestarts >= 0) { "spatialNodeLpMaxRestarts must be >= 0" }
        require(spatialMaxLpBits > 0) { "spatialMaxLpBits must be > 0" }
        require(spatialExactCutAnchorMaxBits > 0) { "spatialExactCutAnchorMaxBits must be > 0" }
        require(spatialExactBoundMaxBits > 0) { "spatialExactBoundMaxBits must be > 0" }
        require(spatialExactRoundingBits in 1..62) { "spatialExactRoundingBits must be in 1..62" }
        require(spatialMaxPropagationSteps > 0) { "spatialMaxPropagationSteps must be > 0" }
        require(spatialMaxExactPropagationSteps > 0) { "spatialMaxExactPropagationSteps must be > 0" }
        require(spatialMinImprovement.isFinite() && spatialMinImprovement >= 0.0) {
            "spatialMinImprovement must be >= 0"
        }
        require(spatialMinExactImprovement.isFinite() && spatialMinExactImprovement >= 0.0) {
            "spatialMinExactImprovement must be >= 0"
        }
        require(polishMaxRounds >= 0) { "polishMaxRounds must be >= 0" }
        require(polishMaxIterations >= 0) { "polishMaxIterations must be >= 0" }
        require(polishRequiredDecrease.isFinite() && polishRequiredDecrease > 0.0 && polishRequiredDecrease <= 1.0) {
            "polishRequiredDecrease must be in (0, 1]"
        }
        require(polishGradientDecrease.isFinite() && polishGradientDecrease > 0.0 && polishGradientDecrease < 1.0) {
            "polishGradientDecrease must be in (0, 1)"
        }
        require(polishInitialEntries > 0) { "polishInitialEntries must be > 0" }
        require(polishInitialRows > 0) { "polishInitialRows must be > 0" }
        require(polishEntriesPerCharge > 0) { "polishEntriesPerCharge must be > 0" }
        require(maxGuardCoefficient > 0L) { "maxGuardCoefficient must be > 0" }
        require(frontierRefutationMaxEntries > 0) { "frontierRefutationMaxEntries must be > 0" }
        require(frontierRefutationMaxWork >= 0L) { "frontierRefutationMaxWork must be >= 0" }
        require(frontierRefutationMaxVerifySteps > 0) { "frontierRefutationMaxVerifySteps must be > 0" }
        require(frontierRefutationMaxVerifyPolls > 0L) { "frontierRefutationMaxVerifyPolls must be > 0" }
        require(compactRefutationMaxDepth > 0) { "compactRefutationMaxDepth must be > 0" }
        require(compactRefutationMaxVisited > 0) { "compactRefutationMaxVisited must be > 0" }
    }

    companion object {
        val DEFAULT: BnbTuning = BnbTuning()
    }
}
