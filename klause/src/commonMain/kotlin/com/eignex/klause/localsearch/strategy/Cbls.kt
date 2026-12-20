package com.eignex.klause.localsearch.strategy

import com.eignex.klause.localsearch.TabuFilter
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.Frontier
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.localsearch.movesource.PairSwap
import com.eignex.klause.localsearch.movesource.PartitionRelocations
import com.eignex.klause.localsearch.movesource.SatisfiedStructured
import com.eignex.klause.localsearch.movesource.StallSwaps
import com.eignex.klause.localsearch.movesource.ViolatedRepairs
import com.eignex.klause.localsearch.schedule.ScheduleBundle
import com.eignex.klause.localsearch.schedule.StallSchedule
import com.eignex.klause.localsearch.schedule.WeightSchedule
import com.eignex.klause.localsearch.scoring.MoveScoring

/**
 * Constraint-Based Local Search as a [SourceDrivenStrategy] recipe. CBLS scores moves against a
 * *global* weighted-violation gradient and escapes plateaus by reweighting plus a stall-gated
 * broadening of the move pool:
 *
 *  - **sources**: violated-factor repairs always; satisfied-factor structured moves + objective-seed
 *    moves at feasibility; and, gated on the stall signal, frontier (neighbour) moves plus score-only
 *    stall swaps.
 *  - **scoring**: [MoveScoring.Weighted] — the learned per-factor gradient (or [MoveScoring.Raw]).
 *  - **acceptance**: [AcceptanceRule.WalkSatNoise] — greedy on the gradient with a noise draw whose
 *    level the stall signal raises from [noiseProbability] to [stallNoise] while stalled.
 *  - **schedule**: the SAPS-style weight bump+smooth ([WeightSchedule.cbls]) and the [StallSchedule]
 *    stall signal (window + effective noise).
 */
@Suppress("FunctionNaming", "LongParameterList")
fun Cbls(
    noiseProbability: Double = 0.05,
    /** Steps without strict improvement before weights are bumped on violated factors. */
    stallSteps: Int = 1,
    /** Per-bump weight increment for violated factors. */
    stallIncrement: Double = 1.0,
    /** Probability of applying a smoothing pass after a stall bump. `0.0` disables smoothing. */
    smoothProb: Double = 0.0,
    /** Smoothing pull strength toward the seeded baseline. Only consulted when [smoothProb] > 0. */
    smoothFactor: Double = 0.8,
    /** Scale on the per-factor smoothing target. Only consulted when [smoothProb] > 0. */
    baseWeight: Double = 1.0,
    /** Cap on violated factors sampled per pick for candidate generation. */
    violatedSampleCount: Int = 4,
    /** Cap on satisfied factors sampled per pick, with one draw reserved for an elected structural global. */
    satisfiedSampleCount: Int = 4,
    /** Steps without a strict cost drop before the plateau-escape sources + raised noise engage.
     *  `0` disables escape (the stall-gated sources never fire). */
    frontierAfterStall: Int = 40,
    /** Cap on frontier (neighbour-variable) moves injected per stalled pick. */
    frontierMoveCap: Int = 32,
    /** Effective noise while stalled, a hotter random walk to step out of the basin. */
    stallNoise: Double = 0.4,
    /** Generic score-only pair-swap candidates drawn per feasible pick (`0` = off): the coordinated
     *  2-flip objective descent for packing plateaus a single flip can't cross. */
    pairSwapCap: Int = 8,
    /** Consecutive feasible-phase picks with no sampled objective-improving move tolerated before a restart.
     *  CBLS samples its sources, so such a pick usually missed an improving move rather than hit a local
     *  optimum. `0` restarts on the first miss. */
    feasibleResampleCap: Int = 32,
    /** Cap on stall-gated, score-only same-domain pair-swap moves (`0` = off), the coordinated exchange that
     *  equal-coefficient-sum plateaus need. */
    stallSwapCap: Int = 0,
    tabu: TabuFilter = TabuFilter.Disabled,
    /** Move-scoring basis: [MoveScoring.Weighted] (learned-weight gradient) or [MoveScoring.Raw]. */
    scoring: MoveScoring = MoveScoring.Weighted,
): SourceDrivenStrategy {
    val sources = buildList {
        add(ConfiguredSource(ViolatedRepairs(violatedSampleCount)))
        add(ConfiguredSource(Frontier(violatedSampleCount, frontierMoveCap), stallGated = true))
        add(ConfiguredSource(SatisfiedStructured.structural(satisfiedSampleCount)))
        add(ConfiguredSource(ObjectiveSeed()))
        add(ConfiguredSource(PartitionRelocations))
        if (pairSwapCap > 0) add(ConfiguredSource(PairSwap(cap = pairSwapCap)))
        if (stallSwapCap > 0) add(ConfiguredSource(StallSwaps(stallSwapCap), stallGated = true))
    }
    return SourceDrivenStrategy(
        sources = sources,
        scoring = scoring,
        acceptance = AcceptanceRule.WalkSatNoise(noiseProbability),
        schedule = ScheduleBundle(
            weights = WeightSchedule.cbls(
                stallSteps = stallSteps,
                stallIncrement = stallIncrement,
                smoothProb = smoothProb,
                smoothFactor = smoothFactor,
                baseWeight = baseWeight,
            ),
            noise = StallSchedule(frontierAfterStall, noiseProbability, stallNoise),
        ),
        tabu = tabu,
        feasibleDescent = FeasibleDescent.SelfOwned,
        feasibleAcceptance = AcceptanceRule.GreedyDescent,
        feasibleResampleCap = feasibleResampleCap,
    )
}
