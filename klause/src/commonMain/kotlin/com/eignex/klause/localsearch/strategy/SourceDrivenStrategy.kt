package com.eignex.klause.localsearch.strategy

import com.eignex.klause.localsearch.DEFAULT_METROPOLIS_TEMPERATURE
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.ScoredObjectiveGuide
import com.eignex.klause.localsearch.TabuFilter
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.filterSink
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.Pool
import com.eignex.klause.localsearch.schedule.ScheduleBundle
import com.eignex.klause.localsearch.schedule.StallSchedule
import com.eignex.klause.localsearch.scoreCandidate
import com.eignex.klause.localsearch.scoring.MoveScoring
import com.eignex.klause.solution.Move
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.IntArrayList
import kotlin.math.exp
import kotlin.math.pow

/**
 * How a strategy conducts the feasible (`cost == 0`) phase of a minimize. Every strategy declares it explicitly,
 * so no portfolio arm falls into a descent it did not ask for.
 */
enum class FeasibleDescent {
    /** Violation-native (probSAT / WalkSAT / feasibility-jump): the strategy does not optimize at
     *  feasibility itself. On a COP the portfolio overlays an `objective ≤ incumbent` factor so the
     *  objective slack re-enters the violation set and is repaired like any constraint; on a CSP the
     *  strategy is a pure feasibility finder. */
    RatchetAsConstraint,

    /** The strategy's own `pickMove` (its sources + [AcceptanceRule]) owns the feasible walk: the engine
     *  commits whatever feasibility-preserving move it picks. CBLS descends greedily on its objective
     *  and structured/pair-swap sources; simulated annealing's Metropolis steps through worse-objective
     *  states. */
    SelfOwned,
}

/**
 * The shared local-search driver, expressed as *policy over move sources*. It collects candidates
 * from a configured set of [com.eignex.klause.localsearch.movesource.MoveSource]s, then scores
 * and selects, applying two gates once:
 *
 *  - **Phase gating** — a source is consulted only when its
 *    [com.eignex.klause.localsearch.movesource.Phase] applies to the current `state.cost`.
 *  - **Noise/score pool split** — [Pool.NoiseEligible] moves are routed to a pool the random/noise
 *    draw can take; [Pool.ScoreOnly] moves (coordinated swaps/chains) compete by score only, never
 *    by dice.
 *
 * Sources are consumed entirely by configuration, so any source is available to any recipe: a focused arm is
 * `{ViolatedRepairs}`, a structured-descent arm adds `{SatisfiedStructured, ObjectiveSeed}`. A recipe's behaviour
 * is its four axes: [sources], [scoring], [acceptance] and [schedule].
 */
class SourceDrivenStrategy(
    /** The sources this strategy draws from, with their per-source caps and enable gates. */
    val sources: List<ConfiguredSource>,
    /** Basis for scoring candidates — weighted/raw net-delta or the shaped break score. */
    val scoring: MoveScoring = MoveScoring.Weighted,
    /** How a scored candidate is selected — greedy, WalkSAT noise, probSAT roulette, skewed-VNS, or SA. */
    val acceptance: AcceptanceRule = AcceptanceRule.Greedy,
    /** The schedule axis: the [ScheduleBundle] of tempo policies — temperature, violation weights,
     *  diversification noise, restart cadence. Each member is driven at its native cadence (weights
     *  per step; temperature per pick; restart by the engine). The default leaves every dimension off. */
    val schedule: ScheduleBundle = ScheduleBundle(),
    /** Tabu filter applied to the combined candidate pool before selection. */
    val tabu: TabuFilter = TabuFilter.Disabled,
    /** Optional perturbation: consulted once per pick before generation; a non-null result is taken
     *  immediately as a diversification kick. The closure owns its own trigger/stall state. */
    val perturbation: ((LocalSearchState) -> Move?)? = null,
    /** How this strategy conducts the feasible (`cost == 0`) phase of a minimize. */
    val feasibleDescent: FeasibleDescent,
    /** Acceptance used only in the feasible (`cost == 0`) phase, when the objective is scored, in place
     *  of [acceptance]. Lets a strategy fight infeasibility with noise but descend the objective
     *  strictly: CBLS sets [AcceptanceRule.GreedyDescent] so it takes only objective-improving moves and
     *  otherwise returns `null` to resample or restart. `null` reuses [acceptance] in both phases. */
    val feasibleAcceptance: AcceptanceRule? = null,
    /** Consecutive missed picks before restarting. The first miss enables bounded board coverage
     *  within the same window. An incomplete pass reports a feasible stall, not a local optimum.
     *  Zero starts coverage directly and restarts on the first miss. */
    val feasibleResampleCap: Int = 0,
) {

    /** A copy with selected axes replaced. */
    fun copy(
        sources: List<ConfiguredSource> = this.sources,
        scoring: MoveScoring = this.scoring,
        acceptance: AcceptanceRule = this.acceptance,
        schedule: ScheduleBundle = this.schedule,
        tabu: TabuFilter = this.tabu,
        perturbation: ((LocalSearchState) -> Move?)? = this.perturbation,
        feasibleDescent: FeasibleDescent = this.feasibleDescent,
        feasibleAcceptance: AcceptanceRule? = this.feasibleAcceptance,
        feasibleResampleCap: Int = this.feasibleResampleCap,
    ): SourceDrivenStrategy = SourceDrivenStrategy(
        sources = sources,
        scoring = scoring,
        acceptance = acceptance,
        schedule = schedule,
        tabu = tabu,
        perturbation = perturbation,
        feasibleDescent = feasibleDescent,
        feasibleAcceptance = feasibleAcceptance,
        feasibleResampleCap = feasibleResampleCap,
    ).also { it.prioritizePrimaryRepairs = prioritizePrimaryRepairs }

    internal var prioritizePrimaryRepairs: Boolean = false

    private val noiseSink = MoveSink()
    private val scoreSink = MoveSink()
    private val alternativeSink = MoveSink()
    private val noiseAdmitted = IntArrayList(INITIAL_POOL_CAPACITY)
    private val scoreAdmitted = IntArrayList(INITIAL_POOL_CAPACITY)
    private val altAdmitted = IntArrayList(INITIAL_POOL_CAPACITY)
    private val extraScore = IntArrayList(INITIAL_POOL_CAPACITY)
    private var probSatScores: DoubleArray = emptyDoubleArray()
    private var probSatWeights: DoubleArray = emptyDoubleArray()
    private var repairSink: MoveSink? = null
    private var repairAlternativeSink: MoveSink? = null

    /** Pick the next move to apply, or `null` when this pick has no accepted candidate. */
    fun pickMove(state: LocalSearchState): Move? = pickMove(state, ExecutionControl.Never)

    internal fun pickMove(state: LocalSearchState, cancellation: ExecutionControl): Move? =
        state.scoringPick(cancellation) {
            val stall = updateSchedules(state) {}
            pickCollectedMove(state, cancellation, stall)
        }

    // A weight pass may suspend, so it must run outside the scoring scope of the pick.
    internal inline fun pickMove(
        state: LocalSearchState,
        cancellation: ExecutionControl,
        weightCheckpoint: () -> Unit,
    ): Move? {
        if (schedule.weights == null) return pickMove(state, cancellation)
        if (cancellation.pollStop()) return null
        val stall = updateSchedules(state, weightCheckpoint)
        return state.scoringPick(cancellation) { pickCollectedMove(state, cancellation, stall) }
    }

    // When a weighted strategy finds no improving move at an infeasible state, escalate violated weights
    // and advance the step clock so reweighting and stall perturbations can reshape the basin instead of
    // discarding the assignment on an immediate restart.
    internal inline fun escalateLocalMinimum(state: LocalSearchState, checkpoint: () -> Unit = {}): Boolean {
        val weights = schedule.weights ?: return false
        if (state.cost <= 0L || state.violated.isEmpty()) return false
        val nextStep = state.tabu.step + 1L
        weights.bumpAtLocalMinimum(
            nextStep,
            state.weights.factorWeights,
            state.weights.baseFactorWeights,
            state.violated,
            state.rng,
            checkpoint,
        )
        state.tabu.step = nextStep
        return true
    }

    private inline fun updateSchedules(state: LocalSearchState, checkpoint: () -> Unit): StallSchedule? {
        val stall = schedule.noise as? StallSchedule
        val fraction = if ((schedule.weights != null || stall != null) && scoring != MoveScoring.Break) {
            state.cumulativeRepairFraction()
        } else {
            0.0
        }
        // Weight maintenance first, so the bumped gradient scores this pick's candidates.
        schedule.weights?.observeStep(state.step, state.cost, fraction)
        schedule.weights?.applyTo(
            state.weights.factorWeights,
            state.weights.baseFactorWeights,
            state.violated,
            state.rng,
            checkpoint,
        )
        // The stall signal: advance the no-progress window, then gate the plateau-escape sources and
        // the effective noise on it. A StallSchedule is the noise member and the gate at once.
        stall?.update(state.step, state.cost, fraction)
        return stall
    }

    private fun pickCollectedMove(
        state: LocalSearchState,
        cancellation: ExecutionControl,
        stall: StallSchedule?,
    ): Move? {
        val stalled = stall?.stalled ?: false
        // A triggered kick pre-empts the normal pick.
        perturbation?.invoke(state)?.let { proposed ->
            val closure = state.booleanRepairs
            if (closure == null) return proposed
            closure.beginScoringBatch()
            closure.close(state, proposed, cancellation)?.let { return it }
        }

        collectMoves(state, cancellation, stalled)
        return selectMove(state, stall, stalled)
    }

    private fun collectMoves(
        state: LocalSearchState,
        cancellation: ExecutionControl,
        stalled: Boolean,
    ) {
        noiseSink.reset(state)
        scoreSink.reset(state)
        alternativeSink.reset(state)
        if (prioritizePrimaryRepairs) {
            noiseSink.alternativeRepairs = alternativeSink
            scoreSink.alternativeRepairs = alternativeSink
        }
        val phaseCost = state.cost
        collectSources(state, cancellation, phaseCost, includeStallGated = stalled)
        // If active infeasible sources produced zero admissible candidates after sink filtering, try any
        // stall-gated escape sources immediately instead of returning null and triggering a full restart.
        if (phaseCost > 0L && !stalled &&
            noiseSink.size == 0 && scoreSink.size == 0 && alternativeSink.size == 0
        ) {
            collectSources(state, cancellation, phaseCost, includeStallGated = true, onlyStallGated = true)
        }
    }

    private fun MoveSink.reset(state: LocalSearchState) {
        clear()
        setRestrictions(state)
    }

    private fun collectSources(
        state: LocalSearchState,
        cancellation: ExecutionControl,
        phaseCost: Long,
        includeStallGated: Boolean,
        onlyStallGated: Boolean = false,
    ) {
        for (cs in sources) {
            if (!cs.enabled) continue
            if (onlyStallGated) {
                if (!cs.stallGated) continue
            } else if (cs.stallGated && !includeStallGated) {
                continue
            }
            if (!cs.effectivePhase.appliesAt(phaseCost)) continue
            val sink = if (cs.source.pool == Pool.NoiseEligible) noiseSink else scoreSink
            val closure = state.booleanRepairs
            if (closure == null) {
                cs.source.generate(state, sink)
            } else {
                val raw = repairSink ?: MoveSink().also { repairSink = it }
                raw.reset(state)
                val alternatives = if (prioritizePrimaryRepairs) {
                    (repairAlternativeSink ?: MoveSink().also { repairAlternativeSink = it }).also {
                        it.reset(state)
                        raw.alternativeRepairs = it
                    }
                } else null
                cs.source.generate(state, raw)
                closure.closeInto(state, raw.list, sink, cancellation)
                if (alternatives != null) closure.closeInto(state, alternatives.list, alternativeSink, cancellation)
            }
        }
    }

    private fun selectMove(
        state: LocalSearchState,
        stall: StallSchedule?,
        stalled: Boolean,
    ): Move? {
        tabu.filterSink(state, noiseSink, noiseAdmitted)
        // While stalled, never let tabu starve the noise pool into a null pick (a restart that discards
        // plateau progress): fall back to the unfiltered candidates so the search keeps walking the plateau.
        if (noiseAdmitted.size == 0 && stalled) {
            for (i in 0 until noiseSink.size) noiseAdmitted.add(i)
        }
        val noisePool = noiseAdmitted
        tabu.filterSink(state, scoreSink, scoreAdmitted)
        tabu.filterSink(state, alternativeSink, altAdmitted)
        val useFeasibleObjective = state.cost == 0L && (
            feasibleAcceptance != null ||
                (feasibleDescent == FeasibleDescent.SelfOwned &&
                    state.shaping.feasibilityGated && state.shaping.objective != null)
            )
        extraScore.clear()
        val preselected = preselectAlternatives(state, noisePool, useFeasibleObjective)
        // The noise schedule retunes its level and steers the acceptance rule (WalkSAT noise / probSAT cb);
        // noise-free rules ignore the level.
        val noiseSchedule = schedule.noise
        val hasCandidates = noisePool.size > 0 || scoreAdmitted.size > 0 || extraScore.size > 0
        val effectiveAcceptance = when {
            state.cost == 0L && feasibleAcceptance != null -> feasibleAcceptance

            noiseSchedule != null && hasCandidates -> {
                if (stall == null) noiseSchedule.observe(state.cost)
                acceptance.steered(noiseSchedule.level)
            }

            else -> acceptance
        }
        // The acceptance rule only reads the temperature (Metropolis); the driver advances the schedule
        // once per pick that sampled the noise pool, so acceptance stays pure. A Metropolis rule with
        // no temperature schedule falls back to a fixed conservative temperature rather than degenerating.
        val temperature = schedule.temperature?.temperature ?: DEFAULT_METROPOLIS_TEMPERATURE
        val move = chooseFromSinks(
            state, effectiveAcceptance, noisePool, scoreAdmitted, extraScore, temperature, useFeasibleObjective,
            preselected?.first, preselected?.second ?: Double.POSITIVE_INFINITY,
        )
        if (effectiveAcceptance is AcceptanceRule.Metropolis && noisePool.size > 0) schedule.temperature?.step()
        return move
    }

    private fun preselectAlternatives(
        state: LocalSearchState,
        noisePool: IntArrayList,
        useFeasibleObjective: Boolean,
    ): Pair<Move, Double>? {
        val pickLimit = state.tuning.maxPickProbeWork
        if (altAdmitted.size == 0 || state.probe.shouldStopPick(pickLimit)) return null
        var bestSink: MoveSink? = null
        var bestIdx = -1
        var bestKey = Double.POSITIVE_INFINITY
        var ties = 0
        fun consider(sink: MoveSink, idx: Int, score: Double) {
            if (score < bestKey) {
                bestSink = sink
                bestIdx = idx
                bestKey = score
                ties = 1
            } else if (score == bestKey && state.rng.nextInt(++ties) == 0) {
                bestSink = sink
                bestIdx = idx
            }
        }
        fun scanPrimary(sink: MoveSink, pool: IntArrayList) {
            for (i in 0 until pool.size) {
                if (bestSink != null && state.probe.shouldStopPick(pickLimit)) return
                val idx = pool[i]
                consider(sink, idx, state.scoreCandidate(sink, idx, scoring, useFeasibleObjective))
            }
        }
        gradeTogether(state, useFeasibleObjective, noisePool, scoreAdmitted, null)
        scanPrimary(noiseSink, noisePool)
        scanPrimary(scoreSink, scoreAdmitted)
        val bestPrimary = bestKey
        if (bestPrimary >= 0.0 && !state.probe.shouldStopPick(pickLimit)) {
            gradeTogether(state, useFeasibleObjective, null, null, altAdmitted)
            for (i in 0 until altAdmitted.size) {
                if (i > 0 && state.probe.shouldStopPick(pickLimit)) break
                val idx = altAdmitted[i]
                val s = state.scoreCandidate(alternativeSink, idx, scoring, useFeasibleObjective)
                if (s < bestPrimary) {
                    extraScore.add(idx)
                    consider(alternativeSink, idx, s)
                }
            }
        }
        return bestSink?.let { it.moveAt(bestIdx) to bestKey }
    }

    @Suppress("LongParameterList")
    private fun chooseFromSinks(
        state: LocalSearchState,
        rule: AcceptanceRule,
        noisePool: IntArrayList,
        scorePool: IntArrayList,
        altPool: IntArrayList,
        temperature: Double,
        useFeasibleObjective: Boolean,
        preselected: Move? = null,
        preselectedKey: Double = Double.POSITIVE_INFINITY,
    ): Move? {
        val rng = state.rng
        return when (rule) {
            AcceptanceRule.Greedy -> bestFromSinks(
                state, noisePool, scorePool, altPool, useFeasibleObjective, false, preselected, preselectedKey,
            )

            AcceptanceRule.GreedyDescent -> bestFromSinks(
                state, noisePool, scorePool, altPool, useFeasibleObjective, true, preselected, preselectedKey,
            )

            is AcceptanceRule.WalkSatNoise -> {
                if (noisePool.size > 0 && rng.nextDouble() < rule.noise) {
                    noiseSink.moveAt(noisePool[rng.nextInt(noisePool.size)])
                } else {
                    bestFromSinks(
                        state, noisePool, scorePool, altPool, useFeasibleObjective, false, preselected, preselectedKey,
                    )
                }
            }

            is AcceptanceRule.ProbSat ->
                chooseProbSat(state, rule, noisePool, scorePool, altPool, useFeasibleObjective)

            AcceptanceRule.Metropolis ->
                chooseMetropolis(state, noisePool, scorePool, altPool, temperature, useFeasibleObjective)
        }
    }

    @Suppress("LongParameterList")
    private fun chooseProbSat(
        state: LocalSearchState,
        rule: AcceptanceRule.ProbSat,
        noisePool: IntArrayList,
        scorePool: IntArrayList,
        altPool: IntArrayList,
        useFeasibleObjective: Boolean,
    ): Move? {
        val n = noisePool.size
        if (n == 0) return bestFromSinks(state, null, scorePool, altPool, useFeasibleObjective, false)
        if (n == 1) return noiseSink.moveAt(noisePool[0])
        if (probSatScores.size < n) {
            probSatScores = DoubleArray(n)
            probSatWeights = DoubleArray(n)
        }
        gradeTogether(state, useFeasibleObjective, noisePool, null, null)
        val pickLimit = state.tuning.maxPickProbeWork
        var minScore = Double.POSITIVE_INFINITY
        var scored = 0
        for (i in 0 until n) {
            if (scored > 0 && state.probe.shouldStopPick(pickLimit)) break
            val s = state.scoreCandidate(noiseSink, noisePool[i], scoring, useFeasibleObjective)
            probSatScores[i] = s
            if (s < minScore) minScore = s
            scored++
        }
        val shift = if (minScore < 0.0) -minScore else 0.0
        var total = 0.0
        for (i in 0 until scored) {
            val w = (rule.eps + probSatScores[i] + shift).pow(-rule.cb)
            probSatWeights[i] = w
            total += w
        }
        val rng = state.rng
        if (total == 0.0) return noiseSink.moveAt(noisePool[rng.nextInt(scored)])
        var draw = rng.nextDouble() * total
        for (i in 0 until scored) {
            draw -= probSatWeights[i]
            if (draw <= 0.0) return noiseSink.moveAt(noisePool[i])
        }
        return noiseSink.moveAt(noisePool[scored - 1])
    }

    @Suppress("LongParameterList")
    private fun chooseMetropolis(
        state: LocalSearchState,
        noisePool: IntArrayList,
        scorePool: IntArrayList,
        altPool: IntArrayList,
        temperature: Double,
        useFeasibleObjective: Boolean,
    ): Move? {
        val n = noisePool.size
        if (n == 0) return bestFromSinks(state, null, scorePool, altPool, useFeasibleObjective, false)
        val rng = state.rng
        val pickLimit = state.tuning.maxPickProbeWork
        for (attempt in 0 until n) {
            if (attempt > 0 && state.probe.shouldStopPick(pickLimit)) break
            val idx = noisePool[rng.nextInt(n)]
            val delta = state.scoreCandidate(noiseSink, idx, scoring, useFeasibleObjective)
            if (delta <= 0.0 || rng.nextDouble() < exp(-delta / temperature)) return noiseSink.moveAt(idx)
        }
        return noiseSink.moveAt(noisePool[rng.nextInt(n)])
    }

    // Lets an objective with batch scoring grade the candidates a scan holds in one go; every other objective is
    // graded move by move inside the scan.
    private fun gradeTogether(
        state: LocalSearchState,
        useFeasibleObjective: Boolean,
        noisePool: IntArrayList?,
        scorePool: IntArrayList?,
        altPool: IntArrayList?,
    ): ScoredObjectiveGuide? {
        val guide = state.scoredGuide ?: return null
        val shaped = state.shaping.shapingLambda != 0.0 && (state.cost == 0L || scoring == MoveScoring.Break)
        if (!useFeasibleObjective && !shaped) return guide
        guide.prefetch(feasibleOnly = useFeasibleObjective) { offer ->
            if (noisePool != null) for (i in 0 until noisePool.size) offer(noiseSink.moveAt(noisePool[i]))
            if (scorePool != null) for (i in 0 until scorePool.size) offer(scoreSink.moveAt(scorePool[i]))
            if (altPool != null) for (i in 0 until altPool.size) offer(alternativeSink.moveAt(altPool[i]))
        }
        return guide
    }

    @Suppress("LongParameterList")
    private fun bestFromSinks(
        state: LocalSearchState,
        noisePool: IntArrayList?,
        scorePool: IntArrayList,
        altPool: IntArrayList,
        useFeasibleObjective: Boolean,
        strictDescent: Boolean,
        preselected: Move? = null,
        preselectedKey: Double = Double.POSITIVE_INFINITY,
    ): Move? {
        if (preselected != null && state.scoredGuide == null) {
            return if (strictDescent && preselectedKey >= 0.0) null else preselected
        }
        val guide = gradeTogether(state, useFeasibleObjective, noisePool, scorePool, altPool)
        while (true) {
            val move = scanSinks(state, noisePool, scorePool, altPool, useFeasibleObjective, strictDescent)
            if (guide == null || !strictDescent || !useFeasibleObjective) return move
            if (move == null) return guide.admittedNeighbour()
            // A refuted improvement keeps its scalar grade, so the next scan passes over it.
            if (guide.confirms(move)) return move
        }
    }

    @Suppress("LongParameterList")
    private fun scanSinks(
        state: LocalSearchState,
        noisePool: IntArrayList?,
        scorePool: IntArrayList,
        altPool: IntArrayList,
        useFeasibleObjective: Boolean,
        strictDescent: Boolean,
    ): Move? {
        val rng = state.rng
        val pickLimit = state.tuning.maxPickProbeWork
        var bestSink: MoveSink? = null
        var bestIdx = -1
        var bestKey = Double.POSITIVE_INFINITY
        var tieCount = 0
        fun scan(sink: MoveSink, pool: IntArrayList?) {
            if (pool == null) return
            for (i in 0 until pool.size) {
                if (bestSink != null && state.probe.shouldStopPick(pickLimit)) return
                val idx = pool[i]
                val k = state.scoreCandidate(sink, idx, scoring, useFeasibleObjective)
                if (k < bestKey) {
                    bestSink = sink
                    bestIdx = idx
                    bestKey = k
                    tieCount = 1
                } else if (k == bestKey) {
                    tieCount++
                    if (rng.nextInt(tieCount) == 0) {
                        bestSink = sink
                        bestIdx = idx
                    }
                }
            }
        }
        scan(noiseSink, noisePool)
        scan(scoreSink, scorePool)
        scan(alternativeSink, altPool)
        val winner = bestSink ?: return null
        if (strictDescent && bestKey >= 0.0) return null
        return winner.moveAt(bestIdx)
    }
}
