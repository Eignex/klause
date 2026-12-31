package com.eignex.klause.presolve

// Fixed non-heuristic presolve constants: diagnostic signature cap, cancellation poll cadences,
// and work-unit accounting weights relative to one simplex operation.

// Prepared-model signature: wider domains hash summary endpoints and counts instead of individual values.
internal const val SIGNATURE_MAX_DOMAIN_ENTRIES: Long = 4096L

// Cancellation poll cadences.
internal const val ROW_SWEEP_POLL_STRIDE: Int = 64
internal const val CLAUSE_SCAN_POLL_MASK: Int = 0xFF

// Matches ROW_SWEEP_POLL_STRIDE (64 iterations) as a power-of-two mask for symmetry incidence and dirty-cell scans.
internal const val SYMMETRY_SCAN_POLL_MASK: Int = 0x3F

// Maximum dense permutation entries (swapCount * discreteVarCount) for mirroring pure scalar transpositions into
// SymmetryHandling; exceeding this skips only the redundant propagator factor while keeping the complete scalar
// Linear/Clause chains, avoiding multi-megabyte permutation arrays on wide multi-component models.
internal const val SYMMETRY_REDUNDANT_HANDLING_ENTRY_LIMIT: Long = 65_536L

// Default per-entry / per-visit work weight shared by passes without a distinct calibration,
// relative to one simplex operation.
internal const val DEFAULT_PASS_WORK_WEIGHT: Long = 10L

// Root construction and root propagation work weights.
internal const val ROOT_CONSTRUCTION_WEIGHT: Long = 53L
internal const val ROOT_PROPAGATION_WEIGHT: Long = 53L

// One-shot level-0 clausal unit propagation visit weight, in simplex-operation units: flat array watch
// scanning without reasons, learned-clause storage or backtracking runs ~13x faster per visit than full
// CP propagator construction/firing.
internal const val CLAUSAL_ROOT_BCP_WORK_WEIGHT: Long = 4L

// Maximum active-factor share (percent) for projecting a non-clausal subset of components into a temporary
// sub-problem for root baking, materialization or probing. Above this threshold, copying and remapping nearly
// every factor costs more than baking in place; exceeding it falls back directly to the whole-model path.
internal const val COMPONENT_PROJECTION_MAX_ACTIVE_PERCENT: Long = 75L

// At-most-one clique merging, in simplex-operation units. The match weight is per factor visited and per
// literal compared against a candidate clique.
internal const val AMO_MATCH_WORK_WEIGHT: Long = 5L
internal const val AMO_INDEX_WORK_PER_LITERAL: Long = 48L
internal const val AMO_FOOTPRINT_WORK_PER_LITERAL: Long = 32L
internal const val AMO_COLLECT_WORK_PER_SLOT: Long = 96L

// Dominated variables safety scan work weight.
internal const val DOMINANCE_SAFETY_VISIT_WORK: Long = 8L

// Rebuilding one full structural-key word during verification, in simplex-operation units; full rekeying
// measures 7k to 15k words per millisecond.
internal const val SYMMETRY_KEY_WORK_WEIGHT: Long = 24L

// Folding one incident Clause word through `remapStructuralHash` inside `portSignature`, in
// simplex-operation units; hashing avoids Factor and StructuralKey allocation on clauses (~6x faster per word
// than full rekeying). Non-clausal factors that allocate/sort or rebuild keys charge SYMMETRY_KEY_WORK_WEIGHT.
internal const val SYMMETRY_PORT_HASH_WORK_WEIGHT: Long = 4L

// Reading an equality row or converting one coefficient to exact form, in simplex-operation units.
internal const val EQUALITY_ROW_READ_WORK_WEIGHT: Long = 45L

// Compact factor expansion work weight per emitted unit, relative to one simplex operation.
internal const val COMPACT_EXPANSION_WORK_WEIGHT: Long = 4L

// Probing single-branch implication lifting work weight per emitted implied 2-clause or variable-bound row,
// funding matrix growth directly from the presolve work budget.
internal const val PROBE_LIFT_WORK_WEIGHT: Long = 32L

// Every heuristic tuning constant of presolve, carried on PresolveConfig so lab sweeps can override
// individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
internal data class PresolveTuning(
    // A cap of one isolates batch overhead on a multi-core allocation. One-core solves stay serial.
    val matrixWorkers: Int = Int.MAX_VALUE,
    // Limit pending proposals and the interval between coordinator stop checks. Short tails run inline.
    val matrixBatchSize: Int = 512,
    // Require several cache lines of pending candidates to amortize publication and join.
    val matrixMinCandidates: Int = 32,
    // Round schedule. The fixpoint is almost always reached well before; reaching this cap exits the round loop and
    // hands the partially reduced model to search. abortFraction stops rounds once relative reduction drops below it.
    val maxPresolveRounds: Int = 16,
    val abortFraction: Double = 0.001,
    // Share of the model that other passes must change before a pass above `PresolveTiming.FAST` runs again,
    // in addition to its observed cost/yield threshold.
    val rerunChangeFraction: Double = 0.01,
    // Caps any single elective pass to at most 1/N of remaining phase budget while N+ passes remain due; exceeding
    // interrupts that pass slice and leaves unspent budget in the pool.
    val maxPassSliceDivisor: Int = 4,
    // Consecutive rounds without complexity reduction before exiting the round loop under a positive
    // abortFraction; allows one follow-up round after a rewrite before handing the reduced model to search.
    val maxNonShrinkingRounds: Int = 2,
    // A non-improving `PresolveTiming.FAST` pass enters `changeForCost` cooldown when it spends at least
    // 1/N of its round slice, preventing heavy uncooled passes from repeating after minor model edits.
    val fastPassCooldownDivisor: Int = 2,
    // Outer presolve + LP-harvest loop: exits after maxPresolveHarvestRounds even if harvest still tightens;
    // preProbingLpBudgetDivisor sizes pre-probing LP component proofs as 1/N of remaining presolve budget;
    // maxFruitlessPreBakeColumns stops pre-bake OBBT after that many fruitless columns.
    val maxPresolveHarvestRounds: Int = 4,
    val preProbingLpBudgetDivisor: Long = 16L,
    val maxFruitlessPreBakeColumns: Int = 6,
    // Integer-variable-to-factor ratio above which affine elimination caps its wide folds.
    val underdeterminedRatio: Int = 8,
    // Matrix occurrence index: variables with more occurrences defer removal to lazy compaction instead of eager swap;
    // tombstones mark a column dirty once raw list length reaches occurrenceCompactRatio * live degree, giving
    // amortized O(1) compaction per tombstone.
    val occurrenceEagerRemoveLimit: Int = 32,
    val occurrenceCompactRatio: Int = 2,
    // Maximum integer domain span over which Diophantine reduction carves interior holes (wider domains still
    // tighten endpoints); affine residue carving derives a 1/4 share ([residueDomainSpanCap]).
    val domainCarveSpanCap: Long = 4096L,
    // Optional overrides on bake-time SAC `propagate` call caps; null follows the selected `PresolveEmphasis`.
    val probeBudgetPerVar: Int? = null,
    val probeTotalBudget: Int? = null,
    // Bounded integer probing and bake-time SAC: depleting credit without refutations or exhausting a 1/N
    // slice of remaining presolve budget stops probing and keeps partial deductions; each refuted value
    // restores integerProbeCreditPerRefutation credits. Matches maxPassSliceDivisor (1/4 of remaining
    // presolve work) so metered DivMod and global probing finish refutations within the sweep allowance.
    val integerProbeInitialCredit: Int = 128,
    val integerProbeCreditPerRefutation: Int = 32,
    val integerProbeBudgetDivisor: Long = 4L,
    // Row visits one interval probe fixpoint may spend, per row of the model; exceeding stops that fixpoint early
    // and keeps partial tightenings.
    val probeSourceVisitsPerRow: Long = 8L,
    // Maximum AMO-clique row width whose pairwise binary exclusions are indexed during finite probing so
    // quadratic indexing stays bounded; wider cliques skip pairwise deduplication while keeping probing sound.
    val probeMaxAmoPairSize: Int = 32,
    // Per-invocation slice of lifted implied 2-clauses and variable-bound rows, preventing dense implication
    // graphs from bloating the LP matrix in one pass. Reaching the slice stops lifting for this invocation while
    // finishing refutations and common bounds, commits buffered lifts, rewinds the resume cursor without marking
    // the pass complete, and returns interrupted so subsequent invocations recover all remaining implications.
    val probeLiftSliceFloor: Int = 64,
    val probeLiftSliceRatio: Double = 0.25,
    // Affine elimination: sparsity/representation heuristics for wide folds on underdetermined models and
    // per-row fold depth within one pass.
    val affineWideFillIn: Int = 64,
    val foldAbsorbCap: Int = 16,
    // Linear sparsification maximum scaling factor applied to a target row to avoid coefficient blowup.
    val subSumMaxScale: Long = 4L,
    // Compact factor expansion: factors exceeding these caps stay unexpanded with their native propagators.
    val maxExpandedBins: Int = 64,
    val compactExpansionTableCap: Long = 65_536L,
) {
    init {
        validateScheduleAndBudgets()
        validateProbingAndLinear()
    }

    // Derived 1/4 share of [domainCarveSpanCap] (1024 at default) for affine residue partner carving, preserving
    // the tighter bound because partner restriction enumerates values against the pivot domain.
    val residueDomainSpanCap: Long get() = domainCarveSpanCap / 4L

    fun probeLiftSlice(liveSlotCount: Int): Int {
        val scaled = (liveSlotCount.toDouble() * probeLiftSliceRatio)
            .coerceAtMost(Int.MAX_VALUE.toDouble())
            .toInt()
        return maxOf(probeLiftSliceFloor, scaled)
    }

    private fun validateScheduleAndBudgets() {
        require(matrixWorkers > 0 && matrixBatchSize >= 2 && matrixMinCandidates >= 2)
        require(maxPresolveRounds >= 0) { "maxPresolveRounds must be non-negative" }
        require(abortFraction.isFinite() && abortFraction in 0.0..1.0) { "abortFraction must be in [0, 1]" }
        require(rerunChangeFraction.isFinite() && rerunChangeFraction in 0.0..1.0) {
            "rerunChangeFraction must be in [0, 1]"
        }
        require(maxPassSliceDivisor > 0) { "maxPassSliceDivisor must be positive" }
        require(maxNonShrinkingRounds > 0) { "maxNonShrinkingRounds must be positive" }
        require(fastPassCooldownDivisor > 0) { "fastPassCooldownDivisor must be positive" }
        require(maxPresolveHarvestRounds >= 0) { "maxPresolveHarvestRounds must be non-negative" }
        require(preProbingLpBudgetDivisor > 0L) { "preProbingLpBudgetDivisor must be positive" }
        require(maxFruitlessPreBakeColumns > 0) { "maxFruitlessPreBakeColumns must be positive" }
        require(underdeterminedRatio > 0) { "underdeterminedRatio must be positive" }
        require(occurrenceEagerRemoveLimit >= 0) { "occurrenceEagerRemoveLimit must be non-negative" }
        require(occurrenceCompactRatio >= 1) { "occurrenceCompactRatio must be positive" }
        require(domainCarveSpanCap >= 0L) { "domainCarveSpanCap must be non-negative" }
    }

    private fun validateProbingAndLinear() {
        require(probeBudgetPerVar == null || probeBudgetPerVar >= 0) { "probeBudgetPerVar must be non-negative" }
        require(probeTotalBudget == null || probeTotalBudget >= 0) { "probeTotalBudget must be non-negative" }
        require(integerProbeInitialCredit >= 0) { "integerProbeInitialCredit must be non-negative" }
        require(integerProbeCreditPerRefutation >= 0) { "integerProbeCreditPerRefutation must be non-negative" }
        require(integerProbeBudgetDivisor > 0L) { "integerProbeBudgetDivisor must be positive" }
        require(probeSourceVisitsPerRow > 0L) { "probeSourceVisitsPerRow must be positive" }
        require(probeMaxAmoPairSize >= 0) { "probeMaxAmoPairSize must be non-negative" }
        require(probeLiftSliceFloor > 0) { "probeLiftSliceFloor must be positive" }
        require(probeLiftSliceRatio.isFinite() && probeLiftSliceRatio >= 0.0) {
            "probeLiftSliceRatio must be non-negative"
        }
        require(affineWideFillIn >= 0) { "affineWideFillIn must be non-negative" }
        require(foldAbsorbCap >= 0) { "foldAbsorbCap must be non-negative" }
        require(subSumMaxScale > 0L) { "subSumMaxScale must be positive" }
        require(maxExpandedBins >= 0) { "maxExpandedBins must be non-negative" }
        require(compactExpansionTableCap >= 0L) { "compactExpansionTableCap must be non-negative" }
    }

    companion object {
        val DEFAULT = PresolveTuning()
    }
}
