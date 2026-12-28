package com.eignex.klause.bnb.linear

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.optimization.NumericalLinearLp
import com.eignex.klause.lp.optimization.NumericalLinearLpResult
import com.eignex.klause.lp.optimization.NumericalPrimalLpScope
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.lp.primal.LpHeuristicSchedule
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.hammingBallRow
import com.eignex.klause.lp.primal.resultBelow
import com.eignex.klause.lp.primal.rinsAgreementTolerance
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round
import kotlin.random.Random

private typealias NumericalOfferFn = (
    DoubleArray,
    SourceCondition,
    NumericalLinearSearch.BranchBox,
    List<ExactRationalInequality>,
    ExecutionControl,
) -> NumericalLinearWitness?

// Float-only MIP primal heuristics for `NumericalLinearSearch` (zero exact fallback):
// - Directed rounding (nearest / up / down) with continuous LP completion when real columns exist.
// - Fractionality-guided LP diving (`divingMaxSteps`, `divingStepIterations`).
// - RENS (Relaxation Enforced Neighborhood Search, Berthold 2014).
// - RINS (Relaxation Induced Neighborhood Search, Danna, Rothberg and Le Pape 2005).
// - Local Branching (Fischetti and Lodi 2003) via a scoped Hamming-distance row.
// - Feasibility Pump (Fischetti, Glover and Lodi 2005) using float L1-distance re-solves.
@Suppress("TooManyFunctions")
internal class NumericalLinearHeuristics(
    private val source: NumericalLinearModel,
    private val lp: NumericalLinearLp,
    private val feasibilityTolerance: Double,
    private val tuning: LpPrimalTuning = LpPrimalTuning.DEFAULT,
    private val randomSeed: Long = 0L,
) {
    private val integralityTol = lpIntegralityTolerance(feasibilityTolerance)
    private val rinsTol = rinsAgreementTolerance(feasibilityTolerance)
    private val nReal = source.problem.numRealVars
    private val nInt = source.problem.numIntVars
    private val schedule = LpHeuristicSchedule(tuning)

    @Suppress("LongParameterList")
    fun runNodeHeuristics(
        depth: Int,
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        primal: DoubleArray,
        incumbent: Pair<Sample, BigFraction>?,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        if (nInt == 0 || stop()) return null
        val guide = incumbent?.first
        val standingVal = incumbent?.second
        val node = Node(ctx, primal, stop) { point -> tryAccept(point, condition, ctx.box, ctx.rows, stop) }

        fun guideNear(point: NumericalLinearWitness?): Sample = checkNotNull(point?.sample ?: guide)
        fun cutoff(point: NumericalLinearWitness?): Double = minOf(
            point?.value?.toDouble() ?: Double.POSITIVE_INFINITY,
            standingVal?.toDouble() ?: Double.POSITIVE_INFINITY,
        )
        return schedule.run(
            depth = depth,
            found = node.roundDirected(guide),
            guided = guide != null,
            anyPoint = false,
            stop = stop,
            better = { a, b -> a.value < b.value },
            trails = { standingVal != null && it.value >= standingVal },
            rens = { node.runRens(guide, cutoff(it)) },
            dive = {
                if (tuning.divingMaxSteps <= 0 || stop()) null
                else node.inScope { scope -> node.dive(scope, primal, guide, tuning.divingMaxSteps) }
            },
            rins = { node.runRins(guideNear(it), cutoff(it)) },
            localBranching = { node.runLocalBranching(guideNear(it), cutoff(it)) },
            pump = node::runFeasibilityPump,
        )
    }

    // One node the heuristics search from: its relaxation, the relaxation's point and how to offer a candidate.
    private inner class Node(
        private val ctx: NumericalLinearSearch.NodeLpContext,
        private val primal: DoubleArray,
        private val stop: ExecutionControl,
        private val offer: (DoubleArray) -> NumericalLinearWitness?,
    ) {
        private val box = ctx.box

        fun <T> inScope(search: (NumericalPrimalLpScope) -> T?): T? =
            lp.withPrimalScope(ctx.rows, (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis, stop, search)

        fun roundDirected(guide: Sample?): NumericalLinearWitness? {
            val modes = if (guide != null) {
                listOf(LpRoundingMode.NEAREST)
            } else {
                listOf(LpRoundingMode.NEAREST, LpRoundingMode.UP, LpRoundingMode.DOWN)
            }
            for (mode in modes) {
                if (stop()) return null
                val rounded = roundIntegerTargets(primal, box, mode) ?: continue
                // Fast check directly at the rounded point (sufficient for pure-integer models or slack rows).
                offerRounded(primal, rounded)?.let { return it }
                // When continuous variables exist, solve the fixed-integer continuous completion LP.
                if (nReal > 0 && !stop()) {
                    val open = IntArrayList()
                    for (id in 0 until nInt) if (!isFixedInBox(id, box)) open.add(id)
                    inScope { scope -> completeReals(scope, open, rounded) }?.let { return it }
                }
            }
            return null
        }

        // Fix the integer columns the relaxation already leaves integral and dive on the fractional ones.
        fun runRens(guide: Sample?, cutoff: Double): NumericalLinearWitness? {
            var unfixed = 0
            var fractional = 0
            val fixed = IntArrayList()
            val targets = LongArray(nInt)
            for (id in 0 until nInt) {
                if (isFixedInBox(id, box)) continue
                val v = primal.getOrElse(nReal + id) { continue }
                if (!v.isFinite()) continue
                unfixed++
                if (abs(v - round(v)) <= integralityTol) {
                    targets[id] = clampToBox(id, round(v).toLong(), box) ?: continue
                    fixed.add(id)
                } else {
                    fractional++
                }
            }
            if (fractional == 0 || fixed.size.toDouble() / unfixed.toDouble() < tuning.rensMinIntegralFraction) {
                return null
            }
            return diveFixed(fixed, targets, tuning.rensMaxSubLpIterations, guide, cutoff)
        }

        // Fix the integer columns on which the relaxation agrees with `guide` and dive on the others.
        fun runRins(guide: Sample, cutoff: Double): NumericalLinearWitness? {
            var unfixed = 0
            val agreed = IntArrayList()
            for (id in 0 until nInt) {
                if (isFixedInBox(id, box) || id !in guide.ints.indices) continue
                val v = primal.getOrElse(nReal + id) { continue }
                if (!v.isFinite()) continue
                val g = guide.ints[id]
                unfixed++
                if (clampToBox(id, g, box) == g && abs(v - g.toDouble()) <= rinsTol) agreed.add(id)
            }
            if (agreed.size == unfixed || agreed.size.toDouble() / unfixed.toDouble() < tuning.rinsMinAgreeFraction) {
                return null
            }
            return diveFixed(agreed, guide.ints, tuning.rinsMaxSubLpIterations, guide, cutoff)
        }

        private fun diveFixed(
            ids: IntArrayList,
            targets: LongArray,
            iterationLimit: Int,
            guide: Sample?,
            cutoff: Double,
        ): NumericalLinearWitness? = if (ids.size == 0) {
            null
        } else {
            inScope { scope ->
                val step = scope.assertBoundsAndSolve(pins(scope, ids, targets), iterationLimit, stop)
                diveBelow(scope, step, cutoff, guide, tuning.divingMaxSteps)
            }
        }

        private fun diveBelow(
            scope: NumericalPrimalLpScope,
            step: LpDiveStep,
            cutoff: Double,
            guide: Sample?,
            maxSteps: Int,
        ): NumericalLinearWitness? {
            val restricted = step.resultBelow(cutoff, ctx.offset.toDouble(), feasibilityTolerance) ?: return null
            return dive(scope, restricted.primal, guide, maxSteps)
        }

        fun runLocalBranching(guide: Sample, cutoff: Double): NumericalLinearWitness? {
            if (tuning.localBranchingMaxDiveSteps <= 0) return null
            val cols = IntArrayList()
            val coeffs = IntArrayList()
            var onesCount = 0L
            for (id in 0 until nInt) {
                if (id !in guide.ints.indices) continue
                val lo = box.lower[id] ?: continue
                val hi = box.upper[id] ?: continue
                if (!lo.isZero || hi != BigFraction.ONE) continue
                val g = guide.ints[id]
                if (g != 0L && g != 1L) continue
                cols.add(nReal + id)
                if (g == 1L) {
                    coeffs.add(-1)
                    onesCount++
                } else {
                    coeffs.add(1)
                }
            }
            if (cols.size < tuning.localBranchingMinBinaryCount) return null
            return inScope { scope ->
                val rhs = tuning.localBranchingRadius.toLong() - onesCount
                val row = hammingBallRow(scope.takeRowId(), cols, coeffs, rhs)
                val step = scope.appendRowAndSolve(row, emptyList(), tuning.localBranchingMaxSubLpIterations, stop)
                diveBelow(scope, step, cutoff, guide, tuning.localBranchingMaxDiveSteps)
            }
        }

        @Suppress("CyclomaticComplexMethod")
        fun runFeasibilityPump(attempt: Long): NumericalLinearWitness? {
            if (tuning.pumpRounds <= 0 || stop()) return null
            val seen = HashSet<String>()
            val rng = Random(randomSeed + attempt)
            var restarts = 0
            var current = primal
            return inScope { scope ->
                repeat(tuning.pumpRounds) {
                    if (stop()) return@inScope null
                    val targets = roundIntegerTargets(current, box, LpRoundingMode.NEAREST) ?: return@inScope null
                    if (!seen.add(targets.joinToString(","))) {
                        if (++restarts > tuning.pumpMaxRestarts) return@inScope null
                        val minFlipLong = tuning.pumpMinFlip.toLong()
                        val flips = saturatedAdd(minFlipLong, rng.nextLong(minFlipLong + 1L))
                            .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
                        perturbNumericalTargets(current, targets, box, flips, rng)
                        seen.add(targets.joinToString(","))
                    }
                    // Check if rounded targets yield a feasible solution (directly or via continuous LP completion).
                    offerRounded(current, targets)?.let { return@inScope it }

                    // Build L1-distance objective toward boundary integer targets.
                    var anyCost = false
                    val distCosts = List(nReal + nInt) { col ->
                        if (col < nReal) {
                            BigFraction.ZERO
                        } else {
                            val id = col - nReal
                            val lo = box.lower[id]?.numeratorLongOrNull()
                            val hi = box.upper[id]?.numeratorLongOrNull()
                            val t = targets[id]
                            when {
                                lo != null && hi != null && lo == hi -> BigFraction.ZERO
                                lo != null && t <= lo -> {
                                    anyCost = true
                                    BigFraction.ONE
                                }
                                hi != null && t >= hi -> {
                                    anyCost = true
                                    BigFraction.MINUS_ONE
                                }
                                else -> BigFraction.ZERO
                            }
                        }
                    }
                    if (!anyCost) return@inScope null
                    val next = scope.solveDistanceObjective(distCosts, tuning.rinsMaxSubLpIterations, stop)
                        ?: return@inScope null
                    current = next.primal
                    if (isAllIntegral(current)) offer(current)?.let { return@inScope it }
                }
                null
            }
        }

        fun dive(
            scope: NumericalPrimalLpScope,
            initialPrimal: DoubleArray,
            guide: Sample?,
            maxSteps: Int,
        ): NumericalLinearWitness? {
            var curPrimal = initialPrimal
            val pinned = BooleanArray(nInt) { isFixedInBox(it, box) }
            var steps = 0
            while (steps < maxSteps && !stop()) {
                var bestId = -1
                var bestDist = Double.POSITIVE_INFINITY
                for (id in 0 until nInt) {
                    if (pinned[id]) continue
                    val v = curPrimal.getOrElse(nReal + id) { continue }
                    if (!v.isFinite()) continue
                    val dist = abs(v - round(v))
                    if (dist <= integralityTol) continue
                    if (dist < bestDist) {
                        bestDist = dist
                        bestId = id
                    }
                }
                if (bestId < 0) break
                val v = curPrimal[nReal + bestId]
                val targetRaw = if (guide != null && bestId in guide.ints.indices &&
                    abs((v - floor(v)) - 0.5) <= integralityTol
                ) {
                    if (guide.ints[bestId] <= floor(v).toLong()) floor(v).toLong() else floor(v).toLong() + 1L
                } else {
                    round(v).toLong()
                }
                val target = clampToBox(bestId, targetRaw, box) ?: return null
                pinned[bestId] = true
                val bounds = ArrayList<LpBoundAssertion>(2)
                addPin(bounds, scope, bestId, target)
                steps++
                when (val step = scope.assertBoundsAndSolve(bounds, tuning.divingStepIterations, stop)) {
                    is LpDiveStep.Optimal -> {
                        curPrimal = step.result.primal
                        if (isAllIntegral(curPrimal)) offer(curPrimal)?.let { return it }
                    }
                    LpDiveStep.Infeasible -> return null
                    LpDiveStep.Stopped -> break
                }
            }
            if (stop()) return null
            val rounded = roundIntegerTargets(curPrimal, box, LpRoundingMode.NEAREST) ?: return null
            offerRounded(curPrimal, rounded)?.let { return it }
            if (nReal == 0 || stop()) return null
            val remaining = IntArrayList()
            for (id in 0 until nInt) if (!pinned[id]) remaining.add(id)
            return if (remaining.size > 0) completeReals(scope, remaining, rounded) else null
        }

        private fun offerRounded(point: DoubleArray, targets: LongArray): NumericalLinearWitness? {
            val direct = point.copyOf()
            for (id in targets.indices) direct[nReal + id] = targets[id].toDouble()
            return offer(direct)
        }

        private fun completeReals(
            scope: NumericalPrimalLpScope,
            ids: IntArrayList,
            targets: LongArray,
        ): NumericalLinearWitness? {
            val step = scope.assertBoundsAndSolve(pins(scope, ids, targets), tuning.rinsMaxSubLpIterations, stop)
            return if (step is LpDiveStep.Optimal) offer(step.result.primal) else null
        }
    }

    private fun pins(scope: NumericalPrimalLpScope, ids: IntArrayList, targets: LongArray): List<LpBoundAssertion> {
        val out = ArrayList<LpBoundAssertion>(ids.size * 2)
        for (i in 0 until ids.size) addPin(out, scope, ids[i], targets[ids[i]])
        return out
    }

    private fun addPin(out: MutableList<LpBoundAssertion>, scope: NumericalPrimalLpScope, id: Int, target: Long) {
        val side = ExactLpSide(ExactLpNumber.of(target))
        out.add(LpBoundAssertion(nReal + id, false, side, scope.takeWitnessId(), scope.scopeDepth))
        out.add(LpBoundAssertion(nReal + id, true, side, scope.takeWitnessId(), scope.scopeDepth))
    }

    private fun roundIntegerTargets(
        primal: DoubleArray,
        box: NumericalLinearSearch.BranchBox,
        mode: LpRoundingMode,
    ): LongArray? {
        return LongArray(nInt) { id ->
            val v = primal.getOrElse(nReal + id) { return null }
            if (!v.isFinite()) return null
            val raw = when (mode) {
                LpRoundingMode.NEAREST -> round(v)
                LpRoundingMode.UP -> ceil(v)
                LpRoundingMode.DOWN -> floor(v)
            }
            if (!raw.isFinite() || abs(raw) > Long.MAX_VALUE.toDouble() / 2.0) return null
            clampToBox(id, raw.toLong(), box) ?: return null
        }
    }

    private fun perturbNumericalTargets(
        primal: DoubleArray,
        targets: LongArray,
        box: NumericalLinearSearch.BranchBox,
        count: Int,
        rng: Random,
    ) {
        val fracIds = IntArrayList()
        val fracVals = ArrayList<Double>()
        val liveIds = IntArrayList()
        for (id in 0 until nInt) {
            if (isFixedInBox(id, box)) continue
            liveIds.add(id)
            val v = primal.getOrElse(nReal + id) { continue }
            val f = abs(v - targets[id].toDouble())
            if (f > integralityTol) {
                fracIds.add(id)
                fracVals.add(f)
            }
        }
        val order = if (fracIds.size == 0) {
            (0 until liveIds.size).shuffled(rng).map { liveIds[it] }
        } else {
            (0 until fracIds.size).sortedByDescending { fracVals[it] }.map { fracIds[it] }
        }
        for (rank in 0 until minOf(count, order.size)) {
            val id = order[rank]
            val cur = targets[id]
            val v = primal.getOrElse(nReal + id) { cur.toDouble() }
            val lo = box.lower[id]?.numeratorLongOrNull()
            val hi = box.upper[id]?.numeratorLongOrNull()
            val next = when {
                v >= cur.toDouble() && (hi == null || cur < hi) -> cur + 1L
                lo == null || cur > lo -> cur - 1L
                hi == null || cur < hi -> cur + 1L
                else -> cur
            }
            targets[id] = clampToBox(id, next, box) ?: cur
        }
    }

    private fun isAllIntegral(primal: DoubleArray): Boolean {
        for (id in 0 until nInt) {
            val v = primal.getOrElse(nReal + id) { return false }
            if (!v.isFinite() || abs(v - round(v)) > integralityTol) return false
        }
        return true
    }

    private fun isFixedInBox(id: Int, box: NumericalLinearSearch.BranchBox): Boolean {
        val lo = box.lower[id] ?: return false
        val hi = box.upper[id] ?: return false
        return lo == hi
    }

    private fun clampToBox(id: Int, value: Long, box: NumericalLinearSearch.BranchBox): Long? {
        var v = value
        box.lower[id]?.numeratorLongOrNull()?.let { if (v < it) v = it }
        box.upper[id]?.numeratorLongOrNull()?.let { if (v > it) v = it }
        val domain = source.problem.intDomainOrNull(id)
        if (domain != null && v !in domain) {
            val up = if (v < domain.max) domain.higher(v) else null
            val down = if (v > domain.min) domain.lower(v) else null
            v = when {
                up != null && down != null -> if (up - v <= v - down) up else down
                up != null -> up
                down != null -> down
                else -> return null
            }
        }
        val lo = box.lower[id]?.numeratorLongOrNull()
        val hi = box.upper[id]?.numeratorLongOrNull()
        if ((lo != null && v < lo) || (hi != null && v > hi)) return null
        return v
    }
}
