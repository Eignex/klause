package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.TuningBounds

// Every tuning constant of LP bounding that is not a float margin, in one place so that each can be read against the
// others. The float margins are in `LpBoundingMargins.kt`; option defaults are on `LpPlan`.

// LP work (simplex plus charged node-LP overhead) done in about one millisecond of LP time; converts time share
// into optional LP work allowance, after which optional node LP stops and CP search continues.
@InternalKlauseApi
const val LP_WORK_PER_MILLI: Long = 20_000L

// Share of the effective root LP work budget granted to one root structural-separator call (0.5%: 1_000_000 ops at
// the default `rootMaxWork = 200_000_000`).
@InternalKlauseApi
const val ROOT_SEPARATOR_WORK_DIVISOR: Long = 200L

// Work operations per unit of size for node-LP costs the simplex does not meter. Exact certification runs on
// rationals, hence its weight.
@InternalKlauseApi
object LpNodeOverhead {
    const val BUILD = 4L
    const val SETUP = 2L
    const val EXACT = 32L
    const val FIXING = 2L
    const val EDIT = 1L
    const val GUIDANCE = 1L
}

// Immutable heuristic tuning constants for LP bounding. Defaults match historical behavior.
@InternalKlauseApi
data class LpBoundingTuning(
    // Effort ladder and separator gate: warmup rounds before demotion or disabling an unproductive separator family,
    // tumbling observation window, exponential reprobe base and ceiling, and cut-rung prune weight; demotion drops
    // optional LP effort while search stays complete.
    val ladderWarmup: Int = 64,
    val ladderWindow: Int = 64,

    // `Int.MAX_VALUE` instead makes a demotion irreversible.
    val ladderReprobeBase: Int = 64,
    val ladderReprobeMax: Int = 8192,

    // Node cut separation runs a few extra LP re-solves, so the cut rung must earn more prunes to hold.
    val ladderCutCostWeight: Int = 3,

    // The rung demotion stops at. A search whose node LPs carry its floor sets `BOUND`: a node without its LP has no
    // floor of its own, so the proof stalls however few prunes a window shows.
    val ladderFloor: LpEffort = LpEffort.OFF,

    // Node work budget. The minimum is a floor rather than an off switch: with a persistent basis a stopped solve is
    // progress the next node resumes from, and it still bounds.
    val minNodeWorkOps: Long = 10_000L,

    // Caps adaptive per-node LP work; a solve reaching it stops, returns its dual bound, and resumes at children.
    val maxNodeWorkOps: Long = 100_000_000L,

    // Starting per-node LP work allowance before adaptation from observed solves.
    val initialNodeWorkOps: Long = 1_000_000L,

    // Multiplier from model extent to target node work budget after a non-degenerate optimum.
    val sizeBudgetExtentFactor: Long = 64L,

    // Degenerate-column share above which the adaptive node work budget shrinks by workBudgetShrinkScale.
    val workBudgetDegenerateShare: Double = 0.3,
    val workBudgetShrinkScale: Int = 10,

    // Eta-chain length before the gated-residual simplex refactorizes. Its pivots accumulate across nodes, so
    // the chain must span many re-solves for the kept factorization to pay; each eta costs one extra sparse
    // pass per FTRAN/BTRAN.
    val gatedUpdateLimit: Int = 400,

    // Root primal guidance and handoff: exceeding rootPrimalGuidanceBytes declines retained primal guidance;
    // rootProgressCheckWork stops handoff deferral when remaining root work is no larger;
    // rootRoundingUnproductiveWorkDivisor caps a root rounding dual LP solve at
    // `rootWorkLimit / rootRoundingUnproductiveWorkDivisor` (4_000_000 ops at default `rootMaxWork = 200_000_000`)
    // when it neither reaches optimality nor raises the root lower bound above the initial baseline, retiring the
    // unfinished rounding cursor and skipping the root feasibility pump so search proceeds without burning the
    // full root LP allowance.
    val rootPrimalGuidanceBytes: Long = 1024L * 1024L,
    val rootProgressCheckWork: Long = 16L,
    val rootRoundingUnproductiveWorkDivisor: Long = 50L,

    // Cut rounds: Gomory cuts cap one round (later rounds can add more); root cut rounds live on
    // `CutTuning.defaultRootCutRounds`.
    val gomoryCutsPerRound: Int = 8,

    // Fewer than the root harvest, since the node solve repeats deeper in the tree; exceeding uses the current LP
    // bound.
    val searchCutRounds: Int = 4,

    // Initial row-activation batch floor; additional violated rows activate in subsequent passes.
    val minRowGenerationBatch: Int = 16,

    // Default unique nogoods retained by LpNogoodPool; once full, further LP nogoods are dropped while search stays
    // complete.
    val lpNogoodPoolDefaultCap: Int = 4096,

    // Probe cap for each shaving, redundancy and implied-equality pass; exceeding stops that pass early and leaves
    // remaining reductions to search.
    val shaveMaxIters: Int = 64,

    // Caps pre-bake OBBT cost (two LP solves per variable); the root bake and harvest cover the rest.
    val obbtMaxVars: Int = 64,

    // RootRelaxationSize.cost ceiling for per-candidate shave, redundancy and equality probes; larger relaxations skip
    // those presolve LP passes and proceed to search.
    val lpHarvestMaxRelaxationCost: Long = 250_000L,

    // Component decomposition and presolve component proofs: models below minComponentCells or outside storage, count,
    // preparation, or block-dimension caps fall back to the monolithic LP or skip presolve component proofs.
    val minComponentCells: Long = 4096L,
    val maxComponentBytes: Long = 16L * 1024 * 1024,
    val maxReuseComponents: Int = 1024,
    val maxComponentPreparationWork: Long = 16_000_000L,
    val componentLadderWindow: Int = 16,
    val componentChecksPerOffer: Int = 256,
    val componentRestorationWorkPerCheck: Long = 8_000L,
    val componentRefutationMargin: Long = 2L,
    val maxProofComponents: Int = 64,
    val maxProofDimension: Int = 16,
) {
    // Node query preparation backoff thresholds derived from `ladderWarmup` (`16` and `4096` at defaults).
    val minQueryPreparationNodes: Int
        get() = (ladderWarmup / 4).coerceAtLeast(1)

    val maxQueryDelay: Int
        get() = minOf(ladderWarmup.toLong() * ladderWarmup.toLong(), Int.MAX_VALUE.toLong()).toInt()

    init {
        TuningBounds.positive(ladderWarmup, "ladderWarmup")
        TuningBounds.positive(ladderWindow, "ladderWindow")
        TuningBounds.positive(ladderReprobeBase, "ladderReprobeBase")
        TuningBounds.positive(ladderReprobeMax, "ladderReprobeMax")
        TuningBounds.positive(ladderCutCostWeight, "ladderCutCostWeight")
        TuningBounds.positive(minNodeWorkOps, "minNodeWorkOps")
        TuningBounds.positive(maxNodeWorkOps, "maxNodeWorkOps")
        TuningBounds.positive(initialNodeWorkOps, "initialNodeWorkOps")
        TuningBounds.positive(sizeBudgetExtentFactor, "sizeBudgetExtentFactor")
        TuningBounds.fraction(workBudgetDegenerateShare, "workBudgetDegenerateShare")
        TuningBounds.positive(workBudgetShrinkScale, "workBudgetShrinkScale")
        TuningBounds.positive(gatedUpdateLimit, "gatedUpdateLimit")
        TuningBounds.nonNegative(rootPrimalGuidanceBytes, "rootPrimalGuidanceBytes")
        TuningBounds.nonNegative(rootProgressCheckWork, "rootProgressCheckWork")
        TuningBounds.positive(rootRoundingUnproductiveWorkDivisor, "rootRoundingUnproductiveWorkDivisor")
        TuningBounds.nonNegative(gomoryCutsPerRound, "gomoryCutsPerRound")
        TuningBounds.nonNegative(searchCutRounds, "searchCutRounds")
        TuningBounds.positive(minRowGenerationBatch, "minRowGenerationBatch")
        TuningBounds.nonNegative(lpNogoodPoolDefaultCap, "lpNogoodPoolDefaultCap")
        TuningBounds.nonNegative(shaveMaxIters, "shaveMaxIters")
        TuningBounds.nonNegative(obbtMaxVars, "obbtMaxVars")
        TuningBounds.nonNegative(lpHarvestMaxRelaxationCost, "lpHarvestMaxRelaxationCost")
        TuningBounds.nonNegative(minComponentCells, "minComponentCells")
        TuningBounds.nonNegative(maxComponentBytes, "maxComponentBytes")
        TuningBounds.nonNegative(maxReuseComponents, "maxReuseComponents")
        TuningBounds.nonNegative(maxComponentPreparationWork, "maxComponentPreparationWork")
        TuningBounds.positive(componentLadderWindow, "componentLadderWindow")
        TuningBounds.positive(componentChecksPerOffer, "componentChecksPerOffer")
        TuningBounds.nonNegative(componentRestorationWorkPerCheck, "componentRestorationWorkPerCheck")
        TuningBounds.nonNegative(componentRefutationMargin, "componentRefutationMargin")
        TuningBounds.nonNegative(maxProofComponents, "maxProofComponents")
        TuningBounds.nonNegative(maxProofDimension, "maxProofDimension")
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT: LpBoundingTuning = LpBoundingTuning()
    }
}
