package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.TuningBounds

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
@InternalKlauseApi
const val ROOT_CONSTRUCTION_WEIGHT: Long = 53L
internal const val ROOT_PROPAGATION_WEIGHT: Long = 53L

// One-shot level-0 clausal unit propagation visit weight, in simplex-operation units: flat array watch
// scanning without reasons, learned-clause storage or backtracking runs ~13x faster per visit than full
// CP propagator construction/firing.
@InternalKlauseApi
const val CLAUSAL_ROOT_BCP_WORK_WEIGHT: Long = 4L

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

// Queue width buckets in OriginalClauseSubsumption: unit, binary, and ternary clauses follow the 3-literal
// inline-short matchShort path, and clauses wider than 3 share the final overflow bucket.
internal const val CLAUSE_SUBSUMPTION_WIDTH_BUCKETS: Int = 4

// Every heuristic tuning constant of presolve, carried on PresolveConfig so lab sweeps can override
// individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
@InternalKlauseApi
data class PresolveTuning(
    // Round schedule: major tier cycles (FAST fixpoint -> MEDIUM -> FAST). Reaching this cap exits
    // the round loop and hands the partially reduced model to search. abortFraction stops rounds once
    // relative complexity reduction drops below it.
    val maxPresolveRounds: Int = 4,
    val abortFraction: Double = 0.001,
    // Maximum consecutive FAST-tier sweeps inside one major cycle before escalating to MEDIUM
    // or exiting; prevents long chains of tiny FAST edits from spinning before MEDIUM passes run.
    val maxFastRoundsPerCycle: Int = 4,
    // Share of the model that other passes must change before a pass above `PresolveTiming.FAST` runs again.
    val rerunChangeFraction: Double = 0.01,
    // Share of the model that other passes must change before a pass that hit its work limit without a
    // reduction runs again (within a lane or across source -> finite); 0.25 avoids repeating dense stalls
    // after minor edits or clause-rewrite churn while still retrying after substantial shrinkage.
    val interruptedRerunChangeFraction: Double = 0.25,
    // Consecutive rounds without complexity reduction before exiting the round loop under a positive
    // abortFraction; allows one follow-up round after a rewrite before handing the reduced model to search.
    val maxNonShrinkingRounds: Int = 2,
    // Deterministic base per-invocation work limits at 1.0x effortScale, calibrated from sweep-v9 so
    // productive invocations finish while dense outliers interrupt cleanly and keep completed edits.
    // Scaled linearly by PresolveEmphasis.effortScale (fast=0.5x, default=1.0x, aggressive=4.0x).
    val fastPassWorkLimit: Long = 5_000_000L,
    val mediumPassWorkLimit: Long = 5_000_000L,
    // Base per-invocation work limit for matrix probing at 1.0x effortScale (~10-15ms ceiling per pass).
    val probePassWorkLimit: Long = 2_000_000L,
    // O(1) outer safety net for optional presolve passes at 1.0x effortScale: clamped between
    // outerSafetyMinWork and outerSafetyMaxWork based on model entries, preventing runaway work across
    // many passes on large models while never touching normal models (<80M work).
    val outerSafetyMinWork: Long = 80_000_000L,
    val outerSafetyMaxWork: Long = 200_000_000L,
    val outerSafetyEntriesMultiplier: Long = 50L,
    // Deterministic work cap for pre-bake wide-domain LP feasibility and OBBT in PresolvePipeline;
    // exceeding stops pre-bake LP and falls through to root baking.
    val preBakeLpWorkLimit: Long = 50_000_000L,
    // Outer presolve + LP-harvest loop: exits after maxPresolveHarvestRounds even if harvest still tightens;
    // maxFruitlessPreBakeColumns stops pre-bake OBBT after that many fruitless columns.
    val maxPresolveHarvestRounds: Int = 4,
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
    // Bounded integer probing: depleting credit without refutations or hitting integerProbeWorkLimit stops
    // probing and keeps partial deductions; each refuted value restores integerProbeCreditPerRefutation credits.
    // Root construction and propagation carry weight 53, so 100M covers ~1.9M raw units (~350ms ceiling) and
    // keeps productive refutations (up to ~60M in sweep-v9) funded; scaled by PresolveEmphasis.effortScale.
    val integerProbeWorkLimit: Long = 100_000_000L,
    val integerProbeInitialCredit: Int = 128,
    val integerProbeCreditPerRefutation: Int = 32,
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
    // Maximum share (1/N) of a symmetry invocation's remaining work budget that one initial
    // Weisfeiler-Leman port-hashing round may cost. Initial refinement needs multiple rounds plus
    // generator search, so graphs exceeding this bail early as interrupted before copying factors
    // or building incidence; larger explicit or unlimited presolve budgets lift the cap.
    val symmetryInitialRoundDivisor: Long = 2L,
) {
    init {
        TuningBounds.nonNegative(maxPresolveRounds, "maxPresolveRounds")
        TuningBounds.fraction(abortFraction, "abortFraction")
        TuningBounds.positive(maxFastRoundsPerCycle, "maxFastRoundsPerCycle")
        TuningBounds.fraction(rerunChangeFraction, "rerunChangeFraction")
        TuningBounds.fraction(interruptedRerunChangeFraction, "interruptedRerunChangeFraction")
        TuningBounds.positive(maxNonShrinkingRounds, "maxNonShrinkingRounds")
        TuningBounds.positive(fastPassWorkLimit, "fastPassWorkLimit")
        TuningBounds.positive(mediumPassWorkLimit, "mediumPassWorkLimit")
        TuningBounds.positive(probePassWorkLimit, "probePassWorkLimit")
        TuningBounds.positive(outerSafetyMinWork, "outerSafetyMinWork")
        TuningBounds.positive(outerSafetyMaxWork, "outerSafetyMaxWork")
        TuningBounds.nonNegative(outerSafetyEntriesMultiplier, "outerSafetyEntriesMultiplier")
        TuningBounds.positive(preBakeLpWorkLimit, "preBakeLpWorkLimit")
        TuningBounds.nonNegative(maxPresolveHarvestRounds, "maxPresolveHarvestRounds")
        TuningBounds.positive(maxFruitlessPreBakeColumns, "maxFruitlessPreBakeColumns")
        TuningBounds.positive(underdeterminedRatio, "underdeterminedRatio")
        TuningBounds.nonNegative(occurrenceEagerRemoveLimit, "occurrenceEagerRemoveLimit")
        TuningBounds.positive(occurrenceCompactRatio, "occurrenceCompactRatio")
        TuningBounds.nonNegative(domainCarveSpanCap, "domainCarveSpanCap")
        TuningBounds.positive(integerProbeWorkLimit, "integerProbeWorkLimit")
        TuningBounds.nonNegative(integerProbeInitialCredit, "integerProbeInitialCredit")
        TuningBounds.nonNegative(integerProbeCreditPerRefutation, "integerProbeCreditPerRefutation")
        TuningBounds.positive(probeSourceVisitsPerRow, "probeSourceVisitsPerRow")
        TuningBounds.nonNegative(probeMaxAmoPairSize, "probeMaxAmoPairSize")
        TuningBounds.positive(probeLiftSliceFloor, "probeLiftSliceFloor")
        TuningBounds.nonNegative(probeLiftSliceRatio, "probeLiftSliceRatio")
        TuningBounds.nonNegative(affineWideFillIn, "affineWideFillIn")
        TuningBounds.nonNegative(foldAbsorbCap, "foldAbsorbCap")
        TuningBounds.positive(subSumMaxScale, "subSumMaxScale")
        TuningBounds.nonNegative(maxExpandedBins, "maxExpandedBins")
        TuningBounds.nonNegative(compactExpansionTableCap, "compactExpansionTableCap")
        TuningBounds.positive(symmetryInitialRoundDivisor, "symmetryInitialRoundDivisor")
    }

    // Derived 1/4 share of [domainCarveSpanCap] (1024 at default) for affine residue partner carving, preserving
    // the tighter bound because partner restriction enumerates values against the pivot domain.
    val residueDomainSpanCap: Long get() = domainCarveSpanCap / 4L

    fun passWorkLimit(pass: PresolvePass, effortScale: Double = 1.0): Long {
        val base = when {
            pass == PresolvePass.PROBE -> probePassWorkLimit
            pass.timing == PresolveTiming.FAST -> fastPassWorkLimit
            else -> mediumPassWorkLimit
        }
        return scaledWork(base, effortScale)
    }

    fun outerSafetyLimit(entries: Long, effortScale: Double): Long {
        val scaledEntries = com.eignex.util.numbers.saturatedMul(
            entries.coerceAtLeast(0L),
            outerSafetyEntriesMultiplier,
        )
        val base = scaledEntries.coerceIn(outerSafetyMinWork, maxOf(outerSafetyMinWork, outerSafetyMaxWork))
        return scaledWork(base, effortScale)
    }

    fun scaledWork(base: Long, effortScale: Double): Long {
        if (effortScale <= 0.0 || base <= 0L) return 0L
        val scaled = base.toDouble() * effortScale
        return if (!scaled.isFinite() || scaled >= Long.MAX_VALUE.toDouble()) {
            Long.MAX_VALUE
        } else {
            scaled.toLong().coerceAtLeast(1L)
        }
    }

    fun scaledCount(base: Int, effortScale: Double): Int {
        if (effortScale <= 0.0 || base <= 0) return 0
        val scaled = base.toDouble() * effortScale
        return if (!scaled.isFinite() || scaled >= Int.MAX_VALUE.toDouble()) {
            Int.MAX_VALUE
        } else {
            scaled.toInt().coerceAtLeast(1)
        }
    }

    fun probeLiftSlice(liveSlotCount: Int, effortScale: Double = 1.0): Int {
        val floor = scaledCount(probeLiftSliceFloor, effortScale)
        val scaled = (liveSlotCount.toDouble() * probeLiftSliceRatio * effortScale)
            .coerceAtMost(Int.MAX_VALUE.toDouble())
            .toInt()
        return maxOf(floor, scaled)
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT = PresolveTuning()
    }
}
