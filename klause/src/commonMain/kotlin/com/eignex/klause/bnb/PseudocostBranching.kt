package com.eignex.klause.bnb

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntIntMap
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.min

/**
 * Shared pseudocost store for branch-and-bound (#4652).
 *
 * Maintains running averages of objective gain per unit of fractionality, per column and direction
 * (down = `x <= floor`, up = `x >= ceil`), with no visit expiry and no agreement test, persisting
 * across restarts, incumbents, and cut rounds. Every strong-branching probe counts as an observation.
 * Unseen columns fall back to the global average across all observed columns (never declaration order).
 */
internal class PseudocostStore(
    val reliabilityThreshold: Int = 8,
) {
    private val downSum = MutableIntDoubleMap()
    private val downCount = MutableIntIntMap()
    private val upSum = MutableIntDoubleMap()
    private val upCount = MutableIntIntMap()

    private var globalDownSum = 0.0
    private var globalDownCount = 0L
    private var globalUpSum = 0.0
    private var globalUpCount = 0L

    fun observe(column: Int, upper: Boolean, deltaObjective: Double, fraction: Double) {
        if (column < 0 || !deltaObjective.isFinite() || !fraction.isFinite()) return
        val dist = if (upper) fraction else 1.0 - fraction
        if (dist <= FRACTION_EPS) return
        val gain = max(0.0, deltaObjective) / dist
        if (!gain.isFinite()) return
        if (upper) {
            downSum.put(column, downSum.getOrDefault(column, 0.0) + gain)
            downCount.put(column, downCount.getOrDefault(column, 0) + 1)
            globalDownSum += gain
            globalDownCount++
        } else {
            upSum.put(column, upSum.getOrDefault(column, 0.0) + gain)
            upCount.put(column, upCount.getOrDefault(column, 0) + 1)
            globalUpSum += gain
            globalUpCount++
        }
    }

    fun downObservations(column: Int): Int = downCount.getOrDefault(column, 0)
    fun upObservations(column: Int): Int = upCount.getOrDefault(column, 0)
    fun minObservations(column: Int): Int = min(downObservations(column), upObservations(column))
    fun hasHistory(column: Int): Boolean = downObservations(column) > 0 || upObservations(column) > 0

    fun isReliable(column: Int): Boolean =
        downObservations(column) >= reliabilityThreshold && upObservations(column) >= reliabilityThreshold

    fun globalAvgDown(): Double = if (globalDownCount > 0L) globalDownSum / globalDownCount else DEFAULT_PSEUDOCOST
    fun globalAvgUp(): Double = if (globalUpCount > 0L) globalUpSum / globalUpCount else DEFAULT_PSEUDOCOST

    fun pseudocostDown(column: Int): Double {
        val c = downCount.getOrDefault(column, 0)
        return if (c > 0) downSum.getOrDefault(column, 0.0) / c else globalAvgDown()
    }

    fun pseudocostUp(column: Int): Double {
        val c = upCount.getOrDefault(column, 0)
        return if (c > 0) upSum.getOrDefault(column, 0.0) / c else globalAvgUp()
    }

    fun estimatedDownGain(column: Int, fraction: Double): Double = pseudocostDown(column) * fraction
    fun estimatedUpGain(column: Int, fraction: Double): Double = pseudocostUp(column) * (1.0 - fraction)

    /** Achterberg product score: `max(d-, eps) * max(d+, eps)`. */
    fun score(downGain: Double, upGain: Double): Double =
        max(downGain, SCORE_EPS) * max(upGain, SCORE_EPS)

    fun estimatedScore(column: Int, fraction: Double): Double =
        score(estimatedDownGain(column, fraction), estimatedUpGain(column, fraction))

    companion object {
        const val SCORE_EPS = 1e-6
        const val FRACTION_EPS = 1e-9
        const val DEFAULT_PSEUDOCOST = 1.0
    }
}

internal sealed interface BranchSelection {
    data class Split(
        val column: Int,
        val value: Double,
        val floorValue: Long,
        val fraction: Double,
        val downGain: Double,
        val upGain: Double,
        val source: BnbBranchSource,
    ) : BranchSelection

    /** A strong-branching probe discovered both children infeasible (or one infeasible child tightened the node). */
    data class DomainTightening(
        val boundChanges: List<BnbBoundChange>,
        val nodeInfeasible: Boolean,
    ) : BranchSelection

    data object None : BranchSelection
}

/**
 * Reliability pseudocost branching with LP-iteration-budgeted strong-branching probes (#4652).
 *
 * Works identically for exact and numerical (float) modes: probing delegates to [BnbNodeAdapter.probeColumn],
 * which runs warm-started float dual simplex under an iteration cap without exact certification.
 */
internal class ReliabilityBrancher(
    val store: PseudocostStore,
    private val config: BnbConfig,
) {
    fun select(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        adapter: BnbNodeAdapter,
        stats: BnbStats,
        stop: ExecutionControl,
    ): BranchSelection {
        val candidates = collectFractionalCandidates(result.primal, adapter)
        if (candidates.isEmpty()) return BranchSelection.None

        if (config.branchingMode == BnbBranchingMode.FIRST_FRACTIONAL) {
            val col = candidates[0]
            val value = result.primal[col]
            val fl = floor(value)
            val frac = value - fl
            val floorLong = fl.toLong()
            return BranchSelection.Split(
                column = col,
                value = value,
                floorValue = floorLong,
                fraction = frac,
                downGain = store.estimatedDownGain(col, frac),
                upGain = store.estimatedUpGain(col, frac),
                source = BnbBranchSource.FALLBACK,
            )
        }

        val count = candidates.size
        val values = DoubleArray(count)
        val fractions = DoubleArray(count)
        val floorLongs = LongArray(count)
        val estScores = DoubleArray(count)
        val downGains = DoubleArray(count)
        val upGains = DoubleArray(count)
        val reliable = BooleanArray(count)
        val hasHist = BooleanArray(count)
        val probed = BooleanArray(count)

        for (i in 0 until count) {
            val col = candidates[i]
            val v = result.primal[col]
            val fl = floor(v)
            val frac = (v - fl).coerceIn(config.integralityTolerance, 1.0 - config.integralityTolerance)
            values[i] = v
            fractions[i] = frac
            floorLongs[i] = fl.toLong()
            val dg = store.estimatedDownGain(col, frac)
            val ug = store.estimatedUpGain(col, frac)
            downGains[i] = dg
            upGains[i] = ug
            estScores[i] = store.score(dg, ug)
            reliable[i] = store.isReliable(col)
            hasHist[i] = store.hasHistory(col)
        }

        // Order candidates by pseudocost score descending; tie-break by most fractional (never declaration order).
        val order = argsortBy(count) { a, b ->
            val cmp = estScores[b].compareTo(estScores[a])
            if (cmp != 0) cmp
            else {
                val fa = min(fractions[a], 1.0 - fractions[a])
                val fb = min(fractions[b], 1.0 - fractions[b])
                fb.compareTo(fa)
            }
        }

        var bestIdx = order[0]
        var bestScore = estScores[bestIdx]
        var bestFromProbe = false

        val allowedProbeIters = config.initialProbeIterations +
            (config.probeIterationRatio * stats.totalLpIterations).toLong()
        var probedCount = 0
        var noImprovement = 0
        val tightenings = ArrayList<BnbBoundChange>()

        for (pos in 0 until count) {
            if (stop()) break
            if (probedCount >= config.maxProbeCandidates) break
            if (noImprovement >= config.probeLookahead && bestFromProbe) break
            if (stats.probeLpIterations >= allowedProbeIters) break

            val idx = order[pos]
            if (reliable[idx]) continue
            val col = candidates[idx]
            val remainingIters = (allowedProbeIters - stats.probeLpIterations)
                .coerceAtMost(2L * config.maxProbeIterationsPerSide)
            val iterLimit = minOf(config.maxProbeIterationsPerSide, maxOf(1, (remainingIters / 2L).toInt()))
            val probe = adapter.probeColumn(node, result, col, floorLongs[idx], iterLimit, stop) ?: continue
            stats.probeLpIterations += probe.totalIterations
            stats.probeCandidatesEvaluated++
            probedCount++
            probed[idx] = true

            val downInf = probe.down.infeasible
            val upInf = probe.up.infeasible
            if (downInf && upInf) {
                if (adapter.numericalMode) {
                    stats.probeInfeasibleFixings++
                    return BranchSelection.DomainTightening(emptyList(), nodeInfeasible = true)
                }
                // In exact mode, float probe infeasibility gives highest branching priority without pruning directly.
                bestIdx = idx
                bestFromProbe = true
                downGains[idx] = Double.POSITIVE_INFINITY
                upGains[idx] = Double.POSITIVE_INFINITY
                break
            }
            if (downInf && adapter.numericalMode) {
                stats.probeInfeasibleFixings++
                tightenings.add(
                    BnbBoundChange(
                        col,
                        upper = false,
                        com.eignex.klause.lp.engine.ExactLpNumber.of(floorLongs[idx] + 1L),
                    ),
                )
                continue
            }
            if (upInf && adapter.numericalMode) {
                stats.probeInfeasibleFixings++
                tightenings.add(
                    BnbBoundChange(col, upper = true, com.eignex.klause.lp.engine.ExactLpNumber.of(floorLongs[idx])),
                )
                continue
            }

            val parentObj = result.objective
            val dg = when {
                downInf -> max(store.globalAvgDown() * 10.0, 1.0)
                probe.down.objective != null -> max(0.0, probe.down.objective - parentObj)
                else -> store.estimatedDownGain(col, fractions[idx])
            }
            val ug = when {
                upInf -> max(store.globalAvgUp() * 10.0, 1.0)
                probe.up.objective != null -> max(0.0, probe.up.objective - parentObj)
                else -> store.estimatedUpGain(col, fractions[idx])
            }

            // Count every completed probe side as a pseudocost observation (#4652).
            if (!downInf && probe.down.objective != null) {
                store.observe(col, upper = true, dg, fractions[idx])
            }
            if (!upInf && probe.up.objective != null) {
                store.observe(col, upper = false, ug, fractions[idx])
            }

            downGains[idx] = dg
            upGains[idx] = ug
            val s = store.score(dg, ug)
            estScores[idx] = s
            if (!bestFromProbe || s > bestScore) {
                bestIdx = idx
                bestScore = s
                bestFromProbe = true
                noImprovement = 0
            } else {
                noImprovement++
            }
        }

        if (tightenings.isNotEmpty()) {
            return BranchSelection.DomainTightening(tightenings, nodeInfeasible = false)
        }

        // Re-check all candidates with updated pseudocost estimates if no probe beat them.
        if (!bestFromProbe) {
            bestIdx = order[0]
            bestScore = estScores[bestIdx]
            for (pos in 1 until count) {
                val idx = order[pos]
                if (estScores[idx] > bestScore) {
                    bestIdx = idx
                    bestScore = estScores[idx]
                }
            }
        }

        val chosenSource = when {
            probed[bestIdx] -> BnbBranchSource.PROBE
            reliable[bestIdx] || hasHist[bestIdx] -> BnbBranchSource.PSEUDOCOST
            else -> BnbBranchSource.FALLBACK
        }
        return BranchSelection.Split(
            column = candidates[bestIdx],
            value = values[bestIdx],
            floorValue = floorLongs[bestIdx],
            fraction = fractions[bestIdx],
            downGain = downGains[bestIdx],
            upGain = upGains[bestIdx],
            source = chosenSource,
        )
    }

    private fun collectFractionalCandidates(primal: DoubleArray, adapter: BnbNodeAdapter): IntArrayList {
        val tol = config.integralityTolerance
        val limit = minOf(primal.size, adapter.numColumns)
        val out = IntArrayList()
        for (col in 0 until limit) {
            if (adapter.columnKind(col) == BnbColumnKind.REAL) continue
            val v = primal[col]
            if (!v.isFinite()) continue
            val fl = floor(v)
            val frac = v - fl
            if (frac <= tol || frac >= 1.0 - tol) continue
            val lo = adapter.columnLower(col)
            val hi = adapter.columnUpper(col)
            if (fl < lo - tol || fl + 1.0 > hi + tol) continue
            if (fl < Long.MIN_VALUE.toDouble() || fl >= Long.MAX_VALUE.toDouble()) continue
            out.add(col)
        }
        return out
    }
}
