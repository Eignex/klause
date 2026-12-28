package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.guarded
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.min

// Shared pseudocost store for branch-and-bound.
//
// Maintains running averages of objective gain per unit of fractionality, per column and direction
// (down = `x <= floor`, up = `x >= ceil`), with no visit expiry and no agreement test, persisting
// across restarts, incumbents, and cut rounds. Every strong-branching probe counts as an observation.
// Unseen columns fall back to the global average across all observed columns (never declaration order).
internal class PseudocostStore(
    val reliabilityThreshold: Int = 4,
    private val integralityTolerance: Double = lpIntegralityTolerance(),
    private val lock: Mutex = Mutex(false),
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
        if (dist <= integralityTolerance) return
        val gain = max(0.0, deltaObjective) / dist
        if (!gain.isFinite()) return
        lock.guarded {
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
    }

    fun downObservations(column: Int): Int = lock.guarded { downCount.getOrDefault(column, 0) }
    fun upObservations(column: Int): Int = lock.guarded { upCount.getOrDefault(column, 0) }
    fun hasHistory(column: Int): Boolean = lock.guarded {
        downCount.getOrDefault(column, 0) > 0 || upCount.getOrDefault(column, 0) > 0
    }

    fun isReliable(column: Int): Boolean = lock.guarded {
        downCount.getOrDefault(column, 0) >= reliabilityThreshold &&
            upCount.getOrDefault(column, 0) >= reliabilityThreshold
    }

    fun globalAvgDown(): Double = lock.guarded {
        if (globalDownCount > 0L) globalDownSum / globalDownCount else DEFAULT_PSEUDOCOST
    }

    fun globalAvgUp(): Double = lock.guarded {
        if (globalUpCount > 0L) globalUpSum / globalUpCount else DEFAULT_PSEUDOCOST
    }

    fun pseudocostDown(column: Int): Double = lock.guarded {
        val c = downCount.getOrDefault(column, 0)
        if (c > 0) downSum.getOrDefault(column, 0.0) / c
        else if (globalDownCount > 0L) globalDownSum / globalDownCount
        else DEFAULT_PSEUDOCOST
    }

    fun pseudocostUp(column: Int): Double = lock.guarded {
        val c = upCount.getOrDefault(column, 0)
        if (c > 0) upSum.getOrDefault(column, 0.0) / c
        else if (globalUpCount > 0L) globalUpSum / globalUpCount
        else DEFAULT_PSEUDOCOST
    }

    fun estimatedDownGain(column: Int, fraction: Double): Double = pseudocostDown(column) * fraction
    fun estimatedUpGain(column: Int, fraction: Double): Double = pseudocostUp(column) * (1.0 - fraction)

    // Achterberg product score: `max(d-, eps) * max(d+, eps)`.
    fun score(downGain: Double, upGain: Double): Double =
        max(downGain, PSEUDOCOST_SCORE_FLOOR) * max(upGain, PSEUDOCOST_SCORE_FLOOR)
}

internal sealed interface BranchSelection {
    data class Split(
        val column: Int,
        val floorValue: Long,
        val fraction: Double,
        val downGain: Double,
        val upGain: Double,
        val source: BnbBranchSource,
    ) : BranchSelection {
        fun children(
            objective: Double,
            downState: Any? = null,
            upState: Any? = null,
            dualBoundCap: Double = Double.POSITIVE_INFINITY,
        ): List<BnbBranchChild> = integerBranchChildren(
            column, floorValue, fraction, preferUpper = upGain < downGain,
            downState = downState, upState = upState,
            downEstimate = objective + downGain, upEstimate = objective + upGain, dualBoundCap = dualBoundCap,
        )
    }

    // A strong-branching probe discovered both children infeasible (or one infeasible child tightened the node).
    data class DomainTightening(
        val boundChanges: List<BnbBoundChange>,
        val nodeInfeasible: Boolean,
        val fallbackSplit: Split? = null,
    ) : BranchSelection

    data object None : BranchSelection
}

// Reliability pseudocost branching with LP-iteration-budgeted strong-branching probes.
//
// Works identically for exact and numerical (float) modes: probing delegates to `BnbLpAdapter.probeColumn`,
// which runs warm-started float dual simplex under an iteration cap without exact certification.
internal class ReliabilityBrancher(
    val store: PseudocostStore,
    private val config: BnbConfig,
) {
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun select(
        node: BnbNode,
        result: BnbNodePoint,
        adapter: BnbBranchColumns,
        stats: BnbStats,
        stop: ExecutionControl,
    ): BranchSelection {
        val candidates = collectFractionalCandidates(result, adapter)
        if (candidates.isEmpty()) return BranchSelection.None

        if (config.branchingMode == BnbBranchingMode.FIRST_FRACTIONAL) {
            val col = candidates[0]
            val value = result.guideValue(col)
            val fl = floor(value)
            val frac = value - fl
            val floorLong = fl.toLong()
            return BranchSelection.Split(
                column = col,
                floorValue = floorLong,
                fraction = frac,
                downGain = store.estimatedDownGain(col, frac),
                upGain = store.estimatedUpGain(col, frac),
                source = BnbBranchSource.FALLBACK,
            )
        }

        val count = candidates.size
        val fractions = DoubleArray(count)
        val floorLongs = LongArray(count)
        val estScores = DoubleArray(count)
        val downGains = DoubleArray(count)
        val upGains = DoubleArray(count)
        val reliable = BooleanArray(count)
        val hasHist = BooleanArray(count)
        val probed = BooleanArray(count)

        // Scale dynamic probing against non-root node LP iterations so an expensive root LP + cut
        // separation pass does not inflate early-tree strong-branching budgets.
        val allowedProbeIters = config.initialProbeIterations +
            (config.probeIterationRatio * stats.nonRootLpIterations).toLong()
        val remainingBudget = (allowedProbeIters - stats.probeLpIterations).coerceAtLeast(0L)
        val effectiveReliability = effectiveReliabilityThreshold(allowedProbeIters, remainingBudget)

        for (i in 0 until count) {
            val col = candidates[i]
            val v = result.guideValue(col)
            val fl = floor(v)
            val frac = (v - fl).coerceIn(config.integralityTolerance, 1.0 - config.integralityTolerance)
            fractions[i] = frac
            floorLongs[i] = fl.toLong()
            val dg = store.estimatedDownGain(col, frac)
            val ug = store.estimatedUpGain(col, frac)
            downGains[i] = dg
            upGains[i] = ug
            estScores[i] = store.score(dg, ug)
            val downObs = store.downObservations(col)
            val upObs = store.upObservations(col)
            reliable[i] = downObs >= effectiveReliability && upObs >= effectiveReliability
            hasHist[i] = downObs > 0 || upObs > 0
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

        var bestMeasuredIdx = -1
        var bestMeasuredScore = Double.NEGATIVE_INFINITY
        for (pos in 0 until count) {
            val idx = order[pos]
            if (reliable[idx]) {
                bestMeasuredIdx = idx
                bestMeasuredScore = estScores[idx]
                break
            }
        }

        val probeLimits = computeProbeLimits(stats, allowedProbeIters, remainingBudget)
        var probedCount = 0
        var nodeProbeIters = 0L
        var noImprovement = 0
        val tightenings = ArrayList<BnbBoundChange>()

        val maxProbePos = if (probeLimits.adaptiveSideLimit > 0) count else 0
        for (pos in 0 until maxProbePos) {
            if (stop()) break
            if (probedCount >= config.maxProbeCandidates) break
            if (noImprovement >= config.probeLookahead && bestMeasuredIdx >= 0) break
            val remainingGlobal = allowedProbeIters - stats.probeLpIterations
            if (remainingGlobal < 2L * probeLimits.minLaunchSideIters) break
            if (probedCount > 0 && nodeProbeIters >= probeLimits.maxNodeProbeIters) break

            val idx = order[pos]
            if (reliable[idx]) continue
            val col = candidates[idx]
            val remainingNode = if (probedCount == 0) {
                remainingGlobal
            } else {
                probeLimits.maxNodeProbeIters - nodeProbeIters
            }
            val remainingIters = minOf(remainingGlobal, remainingNode)
                .coerceAtMost(2L * probeLimits.adaptiveSideLimit)
            if (probedCount > 0 && remainingIters < 2L * probeLimits.minLaunchSideIters) break
            val iterLimit = minOf(probeLimits.adaptiveSideLimit, maxOf(1, (remainingIters / 2L).toInt()))
            if (result !is BnbLpPoint) break
            val probe = result.adapter.probeColumn(node, result.result, col, floorLongs[idx], iterLimit, stop)
                ?: continue
            stats.probeLpIterations += probe.totalIterations
            nodeProbeIters += probe.totalIterations
            stats.probeCandidatesEvaluated++
            probedCount++

            val downInf = probe.down.infeasible
            val upInf = probe.up.infeasible
            if (downInf && upInf) {
                if (result.adapter.numericalMode) {
                    stats.probeInfeasibleFixings++
                    return BranchSelection.DomainTightening(emptyList(), nodeInfeasible = true)
                }
                // In exact mode, float probe infeasibility gets top priority without pruning directly.
                probed[idx] = true
                bestMeasuredIdx = idx
                bestMeasuredScore = Double.POSITIVE_INFINITY
                downGains[idx] = Double.POSITIVE_INFINITY
                upGains[idx] = Double.POSITIVE_INFINITY
                estScores[idx] = Double.POSITIVE_INFINITY
                break
            }
            if (downInf && result.adapter.numericalMode) {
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
            if (upInf && result.adapter.numericalMode) {
                stats.probeInfeasibleFixings++
                tightenings.add(
                    BnbBoundChange(
                        col,
                        upper = true,
                        com.eignex.klause.lp.engine.ExactLpNumber.of(floorLongs[idx]),
                    ),
                )
                continue
            }

            if (!downInf && !upInf && probe.down.objective == null && probe.up.objective == null) continue
            probed[idx] = true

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

            // Count every completed probe side as a pseudocost observation.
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
            if (bestMeasuredIdx < 0 || s > bestMeasuredScore) {
                bestMeasuredIdx = idx
                bestMeasuredScore = s
                noImprovement = 0
            } else {
                noImprovement++
            }
        }

        val bestIdx = selectBestCandidate(order, estScores, fractions, probed, reliable, hasHist)
        val chosenSource = when {
            probed[bestIdx] -> BnbBranchSource.PROBE
            reliable[bestIdx] || hasHist[bestIdx] -> BnbBranchSource.PSEUDOCOST
            else -> BnbBranchSource.FALLBACK
        }
        val split = BranchSelection.Split(
            column = candidates[bestIdx],
            floorValue = floorLongs[bestIdx],
            fraction = fractions[bestIdx],
            downGain = downGains[bestIdx],
            upGain = upGains[bestIdx],
            source = chosenSource,
        )

        if (tightenings.isNotEmpty()) {
            return BranchSelection.DomainTightening(
                boundChanges = tightenings,
                nodeInfeasible = false,
                fallbackSplit = split,
            )
        }

        return split
    }

    private class ProbeLimits(
        val adaptiveSideLimit: Int,
        val minLaunchSideIters: Int,
        val maxNodeProbeIters: Long,
    )

    // Step down reliability as probe budget is consumed so later probes prioritize uninitialized columns
    // instead of refining already-observed ones and hitting a sudden cliff into unprobed fallbacks.
    private fun effectiveReliabilityThreshold(allowedProbeIters: Long, remainingBudget: Long): Int = when {
        config.reliabilityThreshold <= 1 -> config.reliabilityThreshold
        allowedProbeIters <= 0L || remainingBudget <= 0L -> 1
        else -> {
            val ratio = (remainingBudget.toDouble() / allowedProbeIters.toDouble()).coerceIn(0.0, 1.0)
            ceil(config.reliabilityThreshold * ratio).toInt().coerceIn(1, config.reliabilityThreshold)
        }
    }

    private fun computeProbeLimits(
        stats: BnbStats,
        allowedProbeIters: Long,
        remainingBudget: Long,
    ): ProbeLimits {
        if (config.maxProbeIterationsPerSide <= 0) return ProbeLimits(0, 1, 0L)
        val tuning = config.tuning
        val avgNodeIters = when {
            stats.nonRootLpSolves > 0L -> (stats.nonRootLpIterations / stats.nonRootLpSolves).coerceAtLeast(1L)
            stats.nodeLpSolves > 0L -> (stats.totalLpIterations / stats.nodeLpSolves).coerceAtLeast(1L)
            else -> config.maxProbeIterationsPerSide.toLong()
        }
        val minSideFloor = minOf(config.maxProbeIterationsPerSide, tuning.probeMinIterationsPerSide)
        val adaptiveSideLimit = (avgNodeIters * tuning.probeSideNodeIterationFactor)
            .coerceIn(minSideFloor.toLong(), config.maxProbeIterationsPerSide.toLong())
            .toInt()
        val minLaunchSideIters = if (allowedProbeIters > 0L && allowedProbeIters < 2L * minSideFloor) {
            maxOf(1, (allowedProbeIters / 2L).toInt())
        } else {
            maxOf(1, minSideFloor)
        }
        val maxNodeProbeIters = maxOf(
            2L * adaptiveSideLimit,
            remainingBudget / tuning.probeNodeBudgetDivisor,
        )
        return ProbeLimits(adaptiveSideLimit, minLaunchSideIters, maxNodeProbeIters)
    }

    // Prefer any measured or history-backed candidate with positive gain over an unprobed global-average
    // fallback so probe budget exhaustion does not degrade into blind fallback branching.
    @Suppress("LongParameterList")
    private fun selectBestCandidate(
        order: IntArray,
        estScores: DoubleArray,
        fractions: DoubleArray,
        probed: BooleanArray,
        reliable: BooleanArray,
        hasHist: BooleanArray,
    ): Int {
        val scoreFloorSq = PSEUDOCOST_SCORE_FLOOR * PSEUDOCOST_SCORE_FLOOR
        var bestKnownIdx = -1
        var bestKnownScore = Double.NEGATIVE_INFINITY
        var bestKnownFrac = -1.0
        var bestKnownMeasured = false
        var bestUnseenIdx = -1
        for (pos in order.indices) {
            val idx = order[pos]
            val isMeasured = probed[idx] || reliable[idx]
            if (isMeasured || hasHist[idx]) {
                val s = estScores[idx]
                val f = min(fractions[idx], 1.0 - fractions[idx])
                val better = bestKnownIdx < 0 ||
                    s > bestKnownScore ||
                    (s == bestKnownScore && isMeasured && !bestKnownMeasured) ||
                    (s == bestKnownScore && isMeasured == bestKnownMeasured && f > bestKnownFrac)
                if (better) {
                    bestKnownIdx = idx
                    bestKnownScore = s
                    bestKnownFrac = f
                    bestKnownMeasured = isMeasured
                }
            } else if (bestUnseenIdx < 0) {
                bestUnseenIdx = idx
            }
        }
        return when {
            bestKnownIdx >= 0 && bestKnownScore > scoreFloorSq -> bestKnownIdx
            bestUnseenIdx >= 0 -> bestUnseenIdx
            bestKnownIdx >= 0 -> bestKnownIdx
            else -> order[0]
        }
    }

    private fun collectFractionalCandidates(point: BnbNodePoint, adapter: BnbBranchColumns): IntArrayList {
        val tol = config.integralityTolerance
        val limit = minOf(point.guideSize, adapter.numColumns)
        val out = IntArrayList()
        for (col in 0 until limit) {
            if (adapter.columnKind(col) == BnbColumnKind.REAL) continue
            val v = point.guideValue(col)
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
