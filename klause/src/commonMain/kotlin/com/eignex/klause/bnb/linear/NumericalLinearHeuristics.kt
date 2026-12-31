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
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.binaryValue
import com.eignex.klause.lp.primal.diveRounds
import com.eignex.klause.lp.primal.hammingBallRow
import com.eignex.klause.lp.primal.nearestInteger
import com.eignex.klause.lp.primal.neighborhood
import com.eignex.klause.lp.primal.pumpFlips
import com.eignex.klause.lp.primal.pumpRounds
import com.eignex.klause.lp.primal.resultBelow
import com.eignex.klause.lp.primal.rinsAgreementTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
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
    private var rensAttempts = 0L
    private var divingAttempts = 0L
    private var rinsAttempts = 0L
    private var localBranchingAttempts = 0L
    private var pumpAttempts = 0L
    private var rootPumpAttempted = false

    @Suppress("LongParameterList", "CyclomaticComplexMethod")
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

        var best = node.roundDirected(guide)

        fun adopt(candidate: NumericalLinearWitness?) {
            val standing = best
            if (candidate != null && (standing == null || candidate.value < standing.value)) best = candidate
        }

        fun needsPoint(): Boolean = best?.let { standingVal != null && it.value >= standingVal } ?: true
        fun guideNear(): Sample = checkNotNull(best?.sample ?: guide)
        fun cutoff(): Double = minOf(
            best?.value?.toDouble() ?: Double.POSITIVE_INFINITY,
            standingVal?.toDouble() ?: Double.POSITIVE_INFINITY,
        )

        if (needsPoint() && !stop() && (depth == 0 || rensAttempts++ % tuning.rensCadence == 0L)) {
            adopt(node.runRens(guide, cutoff()))
        }
        if (needsPoint() && !stop() && (depth == 0 || divingAttempts++ % tuning.divingCadence == 0L) &&
            tuning.divingMaxSteps > 0 && !stop()
        ) {
            adopt(node.inScope { scope -> node.dive(scope, primal, guide, tuning.divingMaxSteps) })
        }
        if ((guide != null || best != null) && !stop()) {
            val beforeRins = best
            if (depth == 0 || rinsAttempts++ % tuning.rinsCadence == 0L) adopt(node.runRins(guideNear(), cutoff()))
            if (best === beforeRins && !stop() && localBranchingAttempts++ % tuning.localBranchingCadence == 0L) {
                adopt(node.runLocalBranching(guideNear(), cutoff()))
            }
        }
        val runPump = best == null && guide == null && !stop() && if (depth == 0) {
            !rootPumpAttempted
        } else {
            ++pumpAttempts % tuning.pumpPeriodicCadence == 0L
        }
        if (runPump) {
            if (depth == 0) rootPumpAttempted = true
            return node.runFeasibilityPump(pumpAttempts)
        }
        return best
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
            var fractional = false
            val targets = LongArray(nInt)
            val fixed = neighborhood(nInt, tuning.rensMinIntegralFraction) { id ->
                val v = openValue(primal, id)
                if (v.isNaN()) return@neighborhood null
                if (abs(v - round(v)) > integralityTol) {
                    fractional = true
                    return@neighborhood false
                }
                targets[id] = clampToBox(id, round(v).toLong(), box) ?: return@neighborhood false
                true
            }
            if (!fractional || fixed == null) return null
            return diveFixed(fixed, targets, tuning.rensMaxSubLpIterations, guide, cutoff)
        }

        // Fix the integer columns on which the relaxation agrees with `guide` and dive on the others.
        fun runRins(guide: Sample, cutoff: Double): NumericalLinearWitness? {
            val targets = guide.ints
            val agreed = neighborhood(nInt, tuning.rinsMinAgreeFraction) { id ->
                val v = openValue(primal, id)
                if (v.isNaN() || id !in targets.indices) return@neighborhood null
                val g = targets[id]
                clampToBox(id, g, box) == g && abs(v - g.toDouble()) <= rinsTol
            } ?: return null
            return diveFixed(agreed, targets, tuning.rinsMaxSubLpIterations, guide, cutoff)
        }

        private fun diveFixed(
            ids: IntArrayList,
            targets: LongArray,
            iterationLimit: Int,
            guide: Sample?,
            cutoff: Double,
        ): NumericalLinearWitness? = inScope { scope ->
            val step = scope.assertBoundsAndSolve(pins(scope, ids, targets), iterationLimit, stop)
            diveBelow(scope, step, cutoff, guide, tuning.divingMaxSteps)
        }

        // The point's value on an integer the box leaves open; NaN on every other id.
        private fun openValue(point: DoubleArray, id: Int): Double {
            if (isFixedInBox(id, box)) return Double.NaN
            return point.getOrElse(nReal + id) { Double.NaN }.takeIf { it.isFinite() } ?: Double.NaN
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
            val center = guide.ints
            val ball = hammingBallRow(0L, nReal until nReal + nInt, tuning) { col ->
                val id = col - nReal
                val binary = id in center.indices && box.lower[id]?.isZero == true &&
                    box.upper[id] == BigFraction.ONE
                if (binary) binaryValue(center[id]) else null
            } ?: return null
            return inScope { scope ->
                val row = ball.withId(scope.takeRowId())
                val step = scope.appendRowAndSolve(row, emptyList(), tuning.localBranchingMaxSubLpIterations, stop)
                diveBelow(scope, step, cutoff, guide, tuning.localBranchingMaxDiveSteps)
            }
        }

        @Suppress("CyclomaticComplexMethod")
        fun runFeasibilityPump(attempt: Long): NumericalLinearWitness? {
            if (tuning.pumpRounds <= 0 || stop()) return null
            return inScope { scope ->
                pumpRounds(
                    primal, tuning.pumpRounds, tuning.pumpMaxRestarts, tuning.pumpMinFlip, randomSeed + attempt, stop,
                    roundedTargets = { _, current -> roundIntegerTargets(current, box, LpRoundingMode.NEAREST) },
                    keyOf = { it.joinToString(",") },
                    perturb = { current, targets, flips, rng ->
                        perturbNumericalTargets(current, targets, box, flips, rng)
                    },
                ) { current, targets ->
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
                    if (isAllIntegral(next.primal)) offer(next.primal)?.let { return@inScope it }
                    next.primal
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
            val pinned = BooleanArray(nInt) { isFixedInBox(it, box) }
            val guided = guide?.ints
            val last = diveRounds(
                initialPrimal, maxSteps, nInt, integralityTol,
                halted = { stop() },
                valueOf = { point, id ->
                    if (pinned[id]) Double.NaN else point.getOrElse(nReal + id) { Double.NaN }
                },
            ) { id, value ->
                val near = nearestInteger(value, guided?.getOrNull(id), integralityTol)
                val target = clampToBox(id, near, box) ?: return null
                pinned[id] = true
                val bounds = ArrayList<LpBoundAssertion>(2)
                addPin(bounds, scope, id, target)
                val step = scope.assertBoundsAndSolve(bounds, tuning.divingStepIterations, stop)
                if (step is LpDiveStep.Optimal && isAllIntegral(step.result.primal)) {
                    offer(step.result.primal)?.let { return it }
                }
                step
            } ?: return null
            val rounded = roundIntegerTargets(last, box, LpRoundingMode.NEAREST) ?: return null
            offerRounded(last, rounded)?.let { return it }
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
            val raw = mode.integerNear(v)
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
        for (id in pumpFlips(liveIds, fracIds, fracVals, count, rng)) {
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
