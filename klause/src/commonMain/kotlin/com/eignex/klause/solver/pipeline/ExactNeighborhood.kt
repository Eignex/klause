package com.eignex.klause.solver.pipeline

import com.eignex.klause.portfolio.PortfolioLifecycleKind
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeAllowance
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil
import kotlin.random.Random

internal data class ExactNeighborhoodCondition(
    val bools: Map<Int, Boolean>,
    val lower: Map<Int, BigFraction>,
    val upper: Map<Int, BigFraction>,
    val cutoff: BigFraction? = null,
)

internal sealed interface ExactNeighborhoodResult {
    data class Witness(val sample: Sample) : ExactNeighborhoodResult
    data object Refuted : ExactNeighborhoodResult
    data object Undecided : ExactNeighborhoodResult
    data object Paused : ExactNeighborhoodResult
}

internal fun interface ExactNeighborhoodCompletion {
    fun check(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): ExactNeighborhoodResult
}

internal fun interface ExactNeighborhoodProposal {
    fun propose(
        centers: List<BigFraction>, bools: BooleanArray, count: Int, round: Long,
        radius: BigFraction, cutoff: BigFraction?,
    ): ExactNeighborhoodCondition
}

internal class ExactNeighborhood(
    private val boolCount: Int,
    centers: List<BigFraction>,
    private val completion: ExactNeighborhoodCompletion,
    private val objective: LinearObjective? = null,
    private val coordinateValues: (Sample) -> List<BigFraction>,
    private val adaptive: Boolean = false,
    seed: Long = 0,
    private val nodeBudget: NodeAllowance? = null,
    private val maximumMoves: Long = Long.MAX_VALUE,
    private val maximumInstructions: Long = Long.MAX_VALUE,
    private val maximumImprovementMoves: Long? = null,
    private val nativeWork: () -> Long = { 0 },
    private val completionStats: () -> SolveStats = { SolveStats.EMPTY },
    private val onClose: () -> Unit = {},
    private val prepareBooleanCenter: ((ExecutionControl) -> Boolean)? = null,
    private val rootBooleanValue: (Int) -> Boolean? = { null },
    private val rootCoordinateValue: ((Int) -> BigFraction?)? = null,
    private val rootCoordinateCount: Int = centers.size,
    private val proposal: ExactNeighborhoodProposal? = null,
    private val completionExhausted: () -> Boolean = { false },
    private val centerPreparationPending: () -> Boolean = { false },
    private val onProposalOperator: ((Int, Long) -> Unit)? = null,
    private val reviseRefutedCenter: ((MutableList<BigFraction>, BooleanArray,
        ExactNeighborhoodCondition, ExecutionControl) -> Unit)? = null,
    private val continuePausedCompletion: () -> Boolean = { false },
    private val sharedIncumbents: ExactNeighborhoodIncumbents? = null,
) : AutoCloseable {
    init {
        require(rootCoordinateCount in 0..centers.size)
    }

    private val random = Random(seed)
    private var centers = centers.toMutableList()
    private var bools = BooleanArray(boolCount)
    private var radius = BigFraction.ONE
    private var round = 0L
    private var incumbent: Sample? = null
    private var incumbentValue: BigFraction? = null
    private var value: BigFraction? = null
    private var readVersion = 0L
    private var centerVersion = 0L
    private var usedVersion = 0L
    private var receiving: ReceivingCenter? = null
    private val weights = DoubleArray(3) { 1.0 }
    private val sink = SolveStatsSink(if (adaptive) "exact-alns" else "exact-ls").also { it.start() }
    private var moves = 0L
    private var improvementMoves = 0L
    private var stalls = 0L
    private var charged = 0L
    private var closed = false
    private var centerPrepared = prepareBooleanCenter == null
    private var centerCopied = centerPrepared
    private var nextCenterBoolean = 0
    private var nextCenterCoordinate = 0
    private var pending: Pair<Int, ExactNeighborhoodCondition>? = null
    val stats: SolveStats get() = sink.snapshot().mergedWith(completionStats())
    val work: Long get() = charged

    private class ReceivingCenter(val point: VerifiedIncumbent<Sample, BigFraction>, boolCount: Int) {
        val coordinates = mutableListOf<BigFraction>()
        val bools = BooleanArray(boolCount)
        var nextBoolean = 0
    }

    // Adaptive mode draws the neighborhood size by roulette over decaying operator weights, as in adaptive
    // large neighborhood search (S. Ropke and D. Pisinger, Transportation Science 40(4), 2006,
    // https://doi.org/10.1287/trsc.1050.0135).
    private fun operator(): Int {
        if (!adaptive) return if (round % (centers.size + boolCount + 1) == 0L) 2 else 0
        if (round < weights.size) return round.toInt()
        var draw = random.nextDouble() * weights.sum()
        for (i in weights.indices) {
            draw -= weights[i]
            if (draw <= 0) return i
        }
        return weights.lastIndex
    }

    fun advance(
        cancellation: ExecutionControl,
        allowance: Long,
        onIncumbent: (Sample, BigFraction?) -> Unit = { _, _ -> },
    ): Boolean {
        check(!closed) { "neighborhood owner is closed" }
        val end = charged + minOf(allowance.coerceAtLeast(0), Long.MAX_VALUE - charged)
        while (!cancellation() && charged < end && moves < maximumMoves && charged < maximumInstructions &&
            !improvementAllowanceSpent() && nodeBudget?.exhausted() != true && !completionExhausted()) {
            if (pending == null && !receiveCenter(cancellation, end)) return searchAllowanceSpent()
            if (!centerCopied) {
                if (!centerPrepared) {
                    val before = nativeWork()
                    centerPrepared = requireNotNull(prepareBooleanCenter)(cancellation)
                    charge(ceil((nativeWork() - before).coerceAtLeast(0) * 0.8).toLong())
                    if (cancellation()) return searchAllowanceSpent()
                    if (!centerPrepared) {
                        if (centerPreparationPending()) {
                            charge(1)
                            return searchAllowanceSpent()
                        }
                        moves++
                        charge(1)
                        sink.ls.recordCompletion(refuted = false, undecided = true)
                        sink.ls.recordWork(moves, 0, stalls)
                        continue
                    }
                }
                while (nextCenterBoolean < boolCount) {
                    if (cancellation.pollStop() || charged >= end || charged >= maximumInstructions ||
                        nodeBudget?.exhausted() == true || completionExhausted()) return searchAllowanceSpent()
                    rootBooleanValue(nextCenterBoolean)?.let { bools[nextCenterBoolean] = it }
                    nextCenterBoolean++
                    charge(1)
                }
                while (rootCoordinateValue != null && nextCenterCoordinate < rootCoordinateCount) {
                    if (cancellation.pollStop() || charged >= end || charged >= maximumInstructions ||
                        nodeBudget?.exhausted() == true || completionExhausted()) return searchAllowanceSpent()
                    val coordinate = nextCenterCoordinate++
                    rootCoordinateValue.invoke(coordinate)?.let { centers[coordinate] = it }
                    charge(1)
                }
                centerCopied = true
                continue
            }
            val total = centers.size + boolCount
            val operator = pending?.first ?: operator()
            val count = when (operator) {
                0 -> 1
                1 -> maxOf(1, total / 2)
                else -> total
            }
            val before = nativeWork()
            if (pending == null) onProposalOperator?.invoke(operator, round)
            val condition = pending?.second ?: proposal?.propose(centers, bools, count,
                moves, radius, value) ?: run {
                val selected = if (moves == 0L && centerVersion == 0L) emptySet()
                else (0 until total).shuffled(random).take(count).toSet()
                val lower = centers.indices.associateWith { if (it in selected) centers[it] - radius else centers[it] }
                val upper = centers.indices.associateWith { if (it in selected) centers[it] + radius else centers[it] }
                val pins = (0 until boolCount).filter { centers.size + it !in selected }.associateWith { bools[it] }
                ExactNeighborhoodCondition(pins, lower, upper, value)
            }
            pending = operator to condition
            val result = check(condition, cancellation)
            if (result == ExactNeighborhoodResult.Refuted) {
                reviseRefutedCenter?.invoke(centers, bools, condition, cancellation)
            }
            val cost = 1 + ceil((nativeWork() - before).coerceAtLeast(0) * 0.8).toLong()
            charge(cost)
            if (result == ExactNeighborhoodResult.Paused) {
                if (cost > 1L && charged < end && !cancellation() && continuePausedCompletion()) continue
                return searchAllowanceSpent()
            }
            pending = null
            if (incumbent != null || centerVersion != 0L) improvementMoves++
            moves++
            sink.ls.recordCompletion(
                result is ExactNeighborhoodResult.Refuted, result is ExactNeighborhoodResult.Undecided,
            )
            val improved = result is ExactNeighborhoodResult.Witness && accept(result.sample, onIncumbent)
            if (adaptive) weights[operator] = weights[operator] * 0.8 + if (improved) 1.0 else 0.2
            if (improved) {
                radius = BigFraction.ONE
                round = 0
                if (objective == null) {
                    sink.ls.recordWork(moves, 0, stalls)
                    return true
                }
            } else {
                round++
                if (operator == 2 || total == 0) {
                    radius += radius
                    stalls++
                }
            }
            sink.ls.recordWork(moves, 0, stalls)
            if (total == 0) return true
        }
        return searchAllowanceSpent()
    }

    private fun receiveCenter(cancellation: ExecutionControl, end: Long): Boolean {
        val shared = sharedIncumbents ?: return true
        val incoming = receiving ?: run {
            val point = shared.current() ?: return true
            if (point.version <= readVersion) return true
            readVersion = point.version
            shared.observe(PortfolioLifecycleKind.INCUMBENT_READ, readVersion)
            if (value?.let { point.objective >= it } == true) return true
            ReceivingCenter(point, boolCount).also { receiving = it }
        }
        fun hasGrant(): Boolean =
            charged < end && charged < maximumInstructions &&
                nodeBudget?.exhausted() != true && !cancellation.pollStop()
        while (incoming.nextBoolean < boolCount) {
            if (!hasGrant()) return false
            val index = incoming.nextBoolean++
            incoming.bools[index] = incoming.point.assignment.boolValue(index)
            charge(1)
        }
        while (incoming.coordinates.size < centers.size) {
            if (!hasGrant()) return false
            incoming.coordinates.add(shared.coordinate(incoming.point.assignment, incoming.coordinates.size))
            charge(1)
        }
        if (!hasGrant()) return false
        centers = incoming.coordinates
        bools = incoming.bools
        value = incoming.point.objective
        centerVersion = incoming.point.version
        // A complete checked center supplies every coordinate that local root preparation would seed.
        centerCopied = true
        receiving = null
        radius = BigFraction.ONE
        round = 0L
        shared.observe(PortfolioLifecycleKind.INCUMBENT_IMPORTED, centerVersion)
        return true
    }

    private fun check(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): ExactNeighborhoodResult {
        val shared = sharedIncumbents
        val version = centerVersion
        if (shared == null || version == 0L) return completion.check(condition, cancellation)
        return shared.check(condition, cancellation) {
            if (usedVersion != version) {
                usedVersion = version
                shared.observe(PortfolioLifecycleKind.INCUMBENT_CONSUMED, version)
            }
        }
    }

    private fun searchAllowanceSpent(): Boolean = moves >= maximumMoves || charged >= maximumInstructions ||
        improvementAllowanceSpent() || nodeBudget?.exhausted() == true || completionExhausted()

    private fun charge(cost: Long) {
        charged += minOf(cost, Long.MAX_VALUE - charged)
        nodeBudget?.spendMoves(cost)
    }

    private fun improvementAllowanceSpent(): Boolean = (incumbent != null || centerVersion != 0L) &&
        maximumImprovementMoves?.let { improvementMoves >= it } == true

    private fun accept(sample: Sample, onIncumbent: (Sample, BigFraction?) -> Unit): Boolean {
        val candidateValue = objective?.evaluateExact(sample)
        if (value != null && candidateValue != null && candidateValue >= requireNotNull(value)) return false
        incumbent = sample
        incumbentValue = candidateValue
        value = candidateValue
        centerVersion = 0L
        centers = coordinateValues(sample).toMutableList()
        bools = sample.bools
        sink.ls.recordIncumbent(candidateValue?.toDouble() ?: Double.NaN, 0.0, sink.elapsedMs())
        onIncumbent(sample, candidateValue)
        return true
    }

    fun solveResult(reason: TerminationReason): SolveResult = incumbent?.let {
        SolveResult.Sat(it, resultStats(reason))
    }
        ?: SolveResult.Unknown(reason, resultStats(reason))

    fun minimizeResult(reason: TerminationReason): MinimizeResult = incumbent?.let {
        MinimizeResult.BestFound(it, requireNotNull(incumbentValue).toDouble(), reason, resultStats(reason))
    } ?: MinimizeResult.Unknown(reason, resultStats(reason))

    override fun close() {
        if (closed) return
        closed = true
        receiving = null
        onClose()
    }
}

private fun ExactNeighborhood.resultStats(reason: TerminationReason): SolveStats = stats.let {
    it.copy(run = it.run.copy(timedOut = reason == TerminationReason.Timeout))
}
