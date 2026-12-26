package com.eignex.klause.presolve

// Fixed non-heuristic presolve constants: diagnostic signature cap, cancellation poll cadences,
// and work-unit accounting weights relative to one simplex operation.

// Prepared-model signature: wider domains hash summary endpoints and counts instead of individual values.
internal const val SIGNATURE_MAX_DOMAIN_ENTRIES: Long = 4096L

// Cancellation poll cadences.
internal const val ROW_SWEEP_POLL_STRIDE: Int = 64
internal const val CLAUSE_SCAN_POLL_MASK: Int = 0xFF

// Default per-entry / per-visit work weight shared by passes without a distinct calibration,
// relative to one simplex operation.
internal const val DEFAULT_PASS_WORK_WEIGHT: Long = 10L

// Root construction and root propagation work weights.
internal const val ROOT_CONSTRUCTION_WEIGHT: Long = 53L
internal const val ROOT_PROPAGATION_WEIGHT: Long = 53L

// At-most-one clique merging, in simplex-operation units. The match weight is per factor visited and per
// literal compared against a candidate clique.
internal const val AMO_MATCH_WORK_WEIGHT: Long = 5L
internal const val AMO_INDEX_WORK_PER_LITERAL: Long = 48L
internal const val AMO_FOOTPRINT_WORK_PER_LITERAL: Long = 32L
internal const val AMO_COLLECT_WORK_PER_SLOT: Long = 96L

// Dominated variables safety scan work weight.
internal const val DOMINANCE_SAFETY_VISIT_WORK: Long = 8L

// Hashing or rebuilding one structural-key word, in simplex-operation units; refinement rounds measure 7k to
// 15k words per millisecond.
internal const val SYMMETRY_KEY_WORK_WEIGHT: Long = 24L

// Reading an equality row or converting one coefficient to exact form, in simplex-operation units.
internal const val EQUALITY_ROW_READ_WORK_WEIGHT: Long = 45L

// Compact factor expansion work weight per emitted unit, relative to one simplex operation.
internal const val COMPACT_EXPANSION_WORK_WEIGHT: Long = 4L

// Every heuristic tuning constant of presolve, carried on PresolveConfig so lab sweeps can override
// individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
internal data class PresolveTuning(
    // Round schedule. The fixpoint is almost always reached well before; reaching this cap exits the round loop and
    // hands the partially reduced model to search.
    val maxPresolveRounds: Int = 16,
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
    // Matrix occurrence index: variables with more occurrences defer removal to lazy compaction instead of eager swap.
    val occurrenceEagerRemoveLimit: Int = 32,
    // Matrix row sweep: Diophantine reduction skips interior hole carving above the span cap (still tightening
    // endpoints).
    val diophantineDomainSpanCap: Long = 4096L,
    // Bake-time SAC probe budgets, in `propagate` calls. Exceeding per-variable or total budget stops probing that
    // variable or pass, marks the invocation interrupted, and keeps deductions found so far.
    val cappedProbeBudgetPerVar: Int = 256,
    val cappedProbeTotalBudget: Int = 20_000,
    val aggressiveProbeBudgetPerVar: Int = 4_096,
    val aggressiveProbeTotalBudget: Int = 250_000,
    // Bounded integer probing: depleting credit without refutations or exhausting its 1/N slice of remaining
    // presolve budget aborts probing and keeps partial deductions; each refuted value restores
    // integerProbeCreditPerRefutation credits.
    val integerProbeInitialCredit: Int = 128,
    val integerProbeCreditPerRefutation: Int = 32,
    val integerProbeBudgetDivisor: Long = 8L,
    // Row visits one interval probe fixpoint may spend, per row of the model; exceeding stops that fixpoint early
    // and keeps partial tightenings.
    val probeSourceVisitsPerRow: Long = 8L,
    // Affine elimination: sparsity/representation heuristics for residue domain carving, wide folds on
    // underdetermined models, and per-row fold depth within one pass.
    val residueDomainSpanCap: Int = 1024,
    val affineWideFillIn: Int = 64,
    val foldAbsorbCap: Int = 16,
    // Linear sparsification maximum scaling factor applied to a target row to avoid coefficient blowup.
    val subSumMaxScale: Long = 4L,
    // Compact factor expansion: factors exceeding these caps stay unexpanded with their native propagators.
    val maxExpandedBins: Int = 64,
    val complementExpandCap: Long = 65_536L,
    val denseRegularCap: Long = 65_536L,
) {
    init {
        validateScheduleAndBudgets()
        validateProbingAndLinear()
    }

    private fun validateScheduleAndBudgets() {
        require(maxPresolveRounds >= 0) { "maxPresolveRounds must be non-negative" }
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
        require(diophantineDomainSpanCap >= 0L) { "diophantineDomainSpanCap must be non-negative" }
        require(cappedProbeBudgetPerVar >= 0) { "cappedProbeBudgetPerVar must be non-negative" }
        require(cappedProbeTotalBudget >= 0) { "cappedProbeTotalBudget must be non-negative" }
        require(aggressiveProbeBudgetPerVar >= 0) { "aggressiveProbeBudgetPerVar must be non-negative" }
        require(aggressiveProbeTotalBudget >= 0) { "aggressiveProbeTotalBudget must be non-negative" }
    }

    private fun validateProbingAndLinear() {
        require(integerProbeInitialCredit >= 0) { "integerProbeInitialCredit must be non-negative" }
        require(integerProbeCreditPerRefutation >= 0) { "integerProbeCreditPerRefutation must be non-negative" }
        require(integerProbeBudgetDivisor > 0L) { "integerProbeBudgetDivisor must be positive" }
        require(probeSourceVisitsPerRow > 0L) { "probeSourceVisitsPerRow must be positive" }
        require(residueDomainSpanCap >= 0) { "residueDomainSpanCap must be non-negative" }
        require(affineWideFillIn >= 0) { "affineWideFillIn must be non-negative" }
        require(foldAbsorbCap >= 0) { "foldAbsorbCap must be non-negative" }
        require(subSumMaxScale > 0L) { "subSumMaxScale must be positive" }
        require(maxExpandedBins >= 0) { "maxExpandedBins must be non-negative" }
        require(complementExpandCap >= 0L) { "complementExpandCap must be non-negative" }
        require(denseRegularCap >= 0L) { "denseRegularCap must be non-negative" }
    }

    companion object {
        val DEFAULT = PresolveTuning()
    }
}
