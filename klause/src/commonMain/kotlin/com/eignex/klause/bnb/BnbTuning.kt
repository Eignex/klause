package com.eignex.klause.bnb

// Every heuristic tuning constant of the branch-and-bound engine, its spatial search, and its linear authority
// traversal, gathered in one immutable struct carried on `BnbConfig` and `SpatialBnbConfig`. Binary64 facts and
// tolerance-coupled margins remain in `BnbMargins.kt` and `BnbLinearMargins.kt`.
internal data class BnbTuning(
    // Root cut rounds.
    val aggressiveRootCutRounds: Int = 10,
    val rootCutSliceFraction: Double = 0.4,
    // Fractional LP points between two rounding dives below the top of the tree.
    val roundingHeuristicCadence: Long = 8L,
    // Gain per unit of fraction assumed while no branching has been observed.
    val defaultPseudocost: Double = 1.0,
    // Pseudocost branching: the least gain a side scores (fixed-node MIP A/B over 1e-8..1e-4, 3 seeds, tied
    // verdicts, objectives and nodes).
    val pseudocostScoreFloor: Double = 1e-6,
    // Retired rows at which the node LP is compacted.
    val nodeLpCompactRetiredRows: Int = 32,
    // Bits of the widest exact number the spatial search puts in the LP.
    val spatialMaxLpBits: Int = 4096,
    // Spatial propagation steps per run, in numerical and in exact mode.
    val spatialMaxPropagationSteps: Int = 4096,
    val spatialMaxExactPropagationSteps: Int = 128,
    // Spatial propagation keeps a bound only when it moves by more than this share of its size: fixed-node
    // MINLP/QFNRA A/B (2 seeds) showed 1e-9 strictly beats both 1e-11 and 1e-6 on objective quality (`alan`), while
    // `spatialMinExactImprovement` tied verdicts and objectives across 1e-6..1e-2.
    val spatialMinImprovement: Double = 1e-9,
    val spatialMinExactImprovement: Double = 1e-4,
    // Spatial point polish: the Newton rounds, the descent iterations of one round, the share of the error a round
    // may leave, the relative gradient decrease ending CG descent (fixed-node MINLP/QFNRA A/B over 1e-10..1e-6, 2
    // seeds, tied verdicts and objectives), the initial buffer sizes and the row entries that cost one unit of work.
    val polishMaxRounds: Int = 12,
    val polishMaxIterations: Int = 200,
    val polishRequiredDecrease: Double = 0.5,
    val polishGradientDecrease: Double = 1e-8,
    val polishInitialEntries: Int = 32,
    val polishInitialRows: Int = 16,
    val polishEntriesPerCharge: Int = 16,
    // A guard within the integrality tolerance of its value relaxes its row by the coefficient times that tolerance,
    // so a wider row takes a slack instead.
    val maxGuardCoefficient: Long = 10_000L,
    // Exact linear search: the refutations of its compact frontier and the work spent on them, and the memory of the
    // bound coverage it retains.
    val frontierRefutationMaxEntries: Int = 32,
    val frontierRefutationMaxWork: Long = 160_000L,
    val maxRetainedCoverageBytes: Long = 512L * 1024L * 1024L,
) {
    init {
        require(aggressiveRootCutRounds >= 0) { "aggressiveRootCutRounds must be >= 0" }
        require(rootCutSliceFraction.isFinite() && rootCutSliceFraction > 0.0 && rootCutSliceFraction <= 1.0) {
            "rootCutSliceFraction must be in (0, 1]"
        }
        require(roundingHeuristicCadence > 0L) { "roundingHeuristicCadence must be > 0" }
        require(defaultPseudocost.isFinite() && defaultPseudocost > 0.0) { "defaultPseudocost must be > 0" }
        require(pseudocostScoreFloor.isFinite() && pseudocostScoreFloor > 0.0) { "pseudocostScoreFloor must be > 0" }
        require(nodeLpCompactRetiredRows > 0) { "nodeLpCompactRetiredRows must be > 0" }
        require(spatialMaxLpBits > 0) { "spatialMaxLpBits must be > 0" }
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
        require(maxRetainedCoverageBytes > 0L) { "maxRetainedCoverageBytes must be > 0" }
    }

    companion object {
        val DEFAULT: BnbTuning = BnbTuning()
    }
}
