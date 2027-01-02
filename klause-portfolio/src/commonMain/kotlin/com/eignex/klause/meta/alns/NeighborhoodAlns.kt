package com.eignex.klause.meta.alns

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.resources.NodeAllowance
import com.eignex.klause.solver.resources.instructionAllowance
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.bandit.univariate.RouletteWheelBandit
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil
import kotlin.random.Random

@InternalKlauseApi
data class NeighborhoodCondition(
    val bools: Map<Int, Boolean>,
    val lower: Map<Int, BigFraction>,
    val upper: Map<Int, BigFraction>,
    val cutoff: BigFraction? = null,
)

// The tighter value of every coordinate that `bounds` or `fixed` limits, on the lower or the upper side.
@InternalKlauseApi
fun tightestBounds(
    bounds: Map<Int, BigFraction>,
    fixed: Map<Int, BigFraction>,
    lower: Boolean,
): Map<Int, BigFraction> {
    val result = bounds.toMutableMap()
    for ((id, value) in fixed) {
        val old = result[id]
        if (old == null || if (lower) value > old else value < old) result[id] = value
    }
    return result
}

@InternalKlauseApi
sealed interface NeighborhoodResult {
    @InternalKlauseApi
    data class Witness(val sample: Sample) : NeighborhoodResult

    @InternalKlauseApi
    data object Refuted : NeighborhoodResult

    @InternalKlauseApi
    data object Undecided : NeighborhoodResult

    @InternalKlauseApi
    data object Paused : NeighborhoodResult
}

@InternalKlauseApi
fun interface NeighborhoodRepair {
    fun check(condition: NeighborhoodCondition, cancellation: ExecutionControl): NeighborhoodResult
}

@InternalKlauseApi
fun interface NeighborhoodProposal {
    fun propose(
        centers: List<BigFraction>,
        bools: BooleanArray,
        count: Int,
        round: Long,
        radius: BigFraction,
        cutoff: BigFraction?,
    ): NeighborhoodCondition
}

@InternalKlauseApi
fun Problem.coordinateValues(sample: Sample): List<BigFraction> =
    List(numIntVars) { BigFraction.ofInteger(sample.exactIntValue(it)) } + sample.exactReals.orEmpty()

@InternalKlauseApi
fun alnsNativeInstructions(work: Long): Long = instructionAllowance(work.coerceAtLeast(0L))

// The native work that `instructions` pay for.
@InternalKlauseApi
fun alnsNativeWork(instructions: Long): Long =
    if (instructions >= (Long.MAX_VALUE * LS_INSTRUCTIONS_PER_WORK).toLong()) Long.MAX_VALUE
    else ceil(instructions.coerceAtLeast(0L) / LS_INSTRUCTIONS_PER_WORK).toLong()

@InternalKlauseApi
class NeighborhoodAllowance(
    val maximumMoves: Long = Long.MAX_VALUE,
    val maximumInstructions: Long = Long.MAX_VALUE,
    private val nodeBudget: NodeAllowance? = null,
) {
    init {
        require(maximumMoves >= 0L && maximumInstructions >= 0L)
    }

    var moves: Long = 0L
        private set
    var instructions: Long = 0L
        private set
    val exhausted: Boolean
        get() = moves >= maximumMoves || instructions >= maximumInstructions || nodeBudget?.exhausted() == true

    fun chargeInstructions(cost: Long) {
        instructions += minOf(cost, Long.MAX_VALUE - instructions)
        nodeBudget?.spendMoves(cost)
    }

    fun countMove() {
        moves += minOf(1L, Long.MAX_VALUE - moves)
    }

    fun remainingInstructions(sliceEnd: Long): Long = minOf(
        sliceEnd - instructions,
        maximumInstructions - instructions,
        nodeBudget?.movesLeft() ?: Long.MAX_VALUE,
    )
}

// Adaptive large neighborhood search over exact coordinate boxes (S. Ropke and D. Pisinger, Transportation Science
// 40(4), 2006, https://doi.org/10.1287/trsc.1050.0135). A `RouletteWheelBandit` selects how many coordinates to
// release (single, half, or all), widens the box radius on stalls, and delegates repair to the route's exact or
// LP-diving oracle.
@Suppress("LongParameterList", "TooManyFunctions")
@InternalKlauseApi
class NeighborhoodAlns(
    private val boolCount: Int,
    centers: List<BigFraction>,
    private val repair: NeighborhoodRepair,
    private val objective: LinearObjective? = null,
    private val coordinateValues: (Sample) -> List<BigFraction> = { emptyList() },
    seed: Long = 0L,
    nodeBudget: NodeAllowance? = null,
    maximumMoves: Long = Long.MAX_VALUE,
    maximumInstructions: Long = Long.MAX_VALUE,
    private val allowance: NeighborhoodAllowance = NeighborhoodAllowance(maximumMoves, maximumInstructions, nodeBudget),
    private val maximumImprovementMoves: Long? = null,
    private val nativeWork: () -> Long = { 0L },
    private val completionStats: () -> SolveStats = { SolveStats.EMPTY },
    private val onClose: () -> Unit = {},
    private val prepareBooleanCenter: ((ExecutionControl) -> Boolean)? = null,
    private val rootBooleanValue: (Int) -> Boolean? = { null },
    private val rootCoordinateValue: ((Int) -> BigFraction?)? = null,
    private val rootCoordinateCount: Int = centers.size,
    private val proposal: NeighborhoodProposal? = null,
    private val releaseProposal: ((Set<Int>, BigFraction, Random) -> NeighborhoodCondition)? = null,
    private val coordinateCount: Int = centers.size + boolCount,
    private val releaseFirst: Boolean = false,
    private val acceptWitness: ((Sample) -> Boolean)? = null,
    private val stopOnFirstWitness: Boolean = (objective == null && acceptWitness == null),
    private val completionExhausted: () -> Boolean = { false },
    private val centerPreparationPending: () -> Boolean = { false },
    private val continuePausedCompletion: () -> Boolean = { false },
    private val repairWithinWork: ((NeighborhoodCondition, ExecutionControl, () -> Long) -> NeighborhoodResult)? = null,
    private val prepareCenterWithinWork: ((ExecutionControl, () -> Long) -> Boolean)? = null,
    // The allowance then limits which repairs start. A paused one goes on after it is spent, for as many slices as it
    // needs, and only the slice bounds its work.
    private val finishesStartedRepairs: Boolean = false,
    statsBackend: String = "exact-alns",
) : AutoCloseable {
    init {
        require(boolCount >= 0 && coordinateCount >= 0 && rootCoordinateCount in 0..centers.size)
    }

    private val random = Random(seed)
    private val operatorBandit: UnivariateBandit = RouletteWheelBandit(
        nbrArms = NEIGHBORHOOD_BANDIT_ARMS,
        reactionFactor = NEIGHBORHOOD_BANDIT_REACTION,
        segmentLength = 1,
        random = random,
    )
    private var centers = centers.toMutableList()
    private var bools = BooleanArray(boolCount)
    private var radius = BigFraction.ONE
    private var round = 0L
    private var incumbent: Sample? = null
    private var value: BigFraction? = null
    private val sink = SolveStatsSink(statsBackend).also { it.start() }
    private val initialMoves = allowance.moves
    private val initialInstructions = allowance.instructions
    private var improvementMoves = 0L
    private var stalls = 0L
    private var closed = false
    private var finished = false
    private var centerPrepared = prepareBooleanCenter == null && prepareCenterWithinWork == null
    private var centerCopied = centerPrepared
    private var nextCenterBoolean = 0
    private var nextCenterCoordinate = 0
    private var pending: Pair<Int, NeighborhoodCondition>? = null

    val stats: SolveStats get() = sink.snapshot().mergedWith(completionStats())
    val work: Long get() = allowance.instructions - initialInstructions
    val isDone: Boolean get() = finished ||
        (searchAllowanceSpent() && !(finishesStartedRepairs && pending != null))

    private fun chooseOperator(): Int =
        if (round < NEIGHBORHOOD_BANDIT_ARMS) round.toInt() else operatorBandit.choose()

    fun advance(
        cancellation: ExecutionControl,
        sliceInstructions: Long,
        onIncumbent: (Sample, BigFraction?) -> Unit = { _, _ -> },
    ): Boolean {
        require(sliceInstructions >= 0L)
        check(!closed) { "neighborhood owner is closed" }
        if (isDone) return true
        val end = allowance.instructions + minOf(sliceInstructions, Long.MAX_VALUE - allowance.instructions)
        while (!cancellation() && allowance.instructions < end && !isDone) {
            if (!centerCopied) {
                if (!copyCenterStep(cancellation, end)) return isDone
                continue
            }
            val total = coordinateCount
            val operator = pending?.first ?: chooseOperator()
            val count = when (operator) {
                0 -> 1
                1 -> maxOf(1, total / 2)
                else -> total
            }
            val before = nativeWork()
            val condition = pending?.second ?: proposeCondition(total, count)
            pending = operator to condition
            var cost = 0L
            var outcome: NeighborhoodResult? = null
            try {
                outcome = repairWithinWork?.invoke(condition, cancellation) { remainingWork(end, before) }
                    ?: repair.check(condition, cancellation)
            } finally {
                cost = 1L + alnsNativeInstructions(nativeWork() - before)
                allowance.chargeInstructions(cost)
                if (outcome == null) {
                    allowance.countMove()
                    pending = null
                }
            }
            val result = requireNotNull(outcome)
            if (result == NeighborhoodResult.Paused) {
                if (cost > 1L && allowance.instructions < end && !cancellation() && continuePausedCompletion()) continue
                return isDone
            }
            pending = null
            if (incumbent != null) improvementMoves++
            allowance.countMove()
            sink.ls.recordCompletion(
                result is NeighborhoodResult.Refuted,
                result is NeighborhoodResult.Undecided,
            )
            val improved = result is NeighborhoodResult.Witness && accept(result.sample, onIncumbent)
            operatorBandit.update(
                operator,
                if (improved) NEIGHBORHOOD_IMPROVED_REWARD else NEIGHBORHOOD_REJECTED_REWARD,
            )
            if (improved) {
                radius = BigFraction.ONE
                round = 0L
                if (stopOnFirstWitness) {
                    sink.ls.recordWork(allowance.moves - initialMoves, 0L, stalls)
                    finished = true
                    return true
                }
            } else {
                round++
                if (operator == 2 || total == 0 || acceptWitness != null) {
                    radius += radius
                    stalls++
                }
                // The receiver may hold a solution back until its check is affordable, and a check left to the
                // deadline is cut short. Offering at doubling gaps lets a stalled search get it checked in time.
                if (objective != null && (round and (round - 1L)) == 0L) incumbent?.let { onIncumbent(it, value) }
            }
            sink.ls.recordWork(allowance.moves - initialMoves, 0L, stalls)
            if (total == 0) {
                finished = true
                return true
            }
        }
        return isDone
    }

    private fun copyCenterStep(cancellation: ExecutionControl, end: Long): Boolean {
        if (!centerPrepared) {
            val before = nativeWork()
            centerPrepared = prepareCenterWithinWork?.invoke(cancellation) { remainingWork(end, before) }
                ?: requireNotNull(prepareBooleanCenter)(cancellation)
            allowance.chargeInstructions(alnsNativeInstructions(nativeWork() - before))
            if (cancellation()) return false
            if (!centerPrepared) {
                if (centerPreparationPending()) {
                    allowance.chargeInstructions(1L)
                    return false
                }
                allowance.countMove()
                allowance.chargeInstructions(1L)
                sink.ls.recordCompletion(refuted = false, undecided = true)
                sink.ls.recordWork(allowance.moves - initialMoves, 0L, stalls)
                return true
            }
        }
        while (nextCenterBoolean < boolCount) {
            if (cancellation.pollStop() || allowance.instructions >= end || searchAllowanceSpent()) return false
            rootBooleanValue(nextCenterBoolean)?.let { bools[nextCenterBoolean] = it }
            nextCenterBoolean++
            allowance.chargeInstructions(1L)
        }
        while (rootCoordinateValue != null && nextCenterCoordinate < rootCoordinateCount) {
            if (cancellation.pollStop() || allowance.instructions >= end || searchAllowanceSpent()) return false
            val coordinate = nextCenterCoordinate++
            rootCoordinateValue.invoke(coordinate)?.let { centers[coordinate] = it }
            allowance.chargeInstructions(1L)
        }
        centerCopied = true
        return true
    }

    private fun proposeCondition(total: Int, count: Int): NeighborhoodCondition {
        val currentMoves = allowance.moves - initialMoves
        proposal?.let { return it.propose(centers, bools, count, currentMoves, radius, value) }
        val selected = when {
            total == 0 -> emptySet()
            currentMoves == 0L && !releaseFirst -> emptySet()
            else -> (0 until total).shuffled(random).take(count).toSet()
        }
        releaseProposal?.let { return it(selected, radius, random) }
        val lower = centers.indices.associateWith { if (it in selected) centers[it] - radius else centers[it] }
        val upper = centers.indices.associateWith { if (it in selected) centers[it] + radius else centers[it] }
        val pins = (0 until boolCount).filter { centers.size + it !in selected }.associateWith { bools[it] }
        return NeighborhoodCondition(pins, lower, upper, value)
    }

    private fun searchAllowanceSpent(): Boolean = allowance.exhausted ||
        improvementAllowanceSpent() || completionExhausted()

    private fun remainingWork(end: Long, before: Long): Long {
        val remaining = if (finishesStartedRepairs) end - allowance.instructions
        else allowance.remainingInstructions(end)
        // Reserve the unbilled neighborhood moves after any direct node charges by the query.
        val unpaidWork = (nativeWork() - before).coerceAtLeast(0L)
        return (remaining - 1L - unpaidWork).coerceAtLeast(0L)
    }

    private fun improvementAllowanceSpent(): Boolean = incumbent != null &&
        maximumImprovementMoves?.let { improvementMoves >= it } == true

    private fun accept(sample: Sample, onIncumbent: (Sample, BigFraction?) -> Unit): Boolean {
        acceptWitness?.let { accept ->
            if (!accept(sample)) return false
            incumbent = sample
            onIncumbent(sample, null)
            return true
        }
        val candidateValue = objective?.evaluateExact(sample)
        if (value != null && candidateValue != null && candidateValue >= requireNotNull(value)) return false
        incumbent = sample
        value = candidateValue
        centers = coordinateValues(sample).toMutableList()
        bools = sample.bools
        sink.ls.recordIncumbent(candidateValue?.toDouble() ?: Double.NaN, 0.0, sink.elapsedMs())
        onIncumbent(sample, candidateValue)
        return true
    }

    fun solveResult(reason: TerminationReason): SolveResult = incumbent?.let {
        SolveResult.Sat(it, resultStats(reason))
    } ?: SolveResult.Unknown(reason, resultStats(reason))

    fun minimizeResult(reason: TerminationReason, score: ((Sample) -> Double)? = null): MinimizeResult =
        incumbent?.let {
            val objectiveValue = value?.toDouble() ?: requireNotNull(score)(it)
            MinimizeResult.BestFound(it, objectiveValue, reason, resultStats(reason))
        } ?: MinimizeResult.Unknown(reason, resultStats(reason))

    override fun close() {
        if (closed) return
        closed = true
        sink.stop()
        onClose()
    }
}

private fun NeighborhoodAlns.resultStats(reason: TerminationReason): SolveStats = stats.let {
    it.copy(run = it.run.copy(timedOut = reason == TerminationReason.Timeout))
}
