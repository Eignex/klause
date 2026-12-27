package com.eignex.klause.bnb.linear

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.optimization.NumericalLinearLp
import com.eignex.klause.lp.optimization.NumericalLinearLpResult
import com.eignex.klause.lp.optimization.NumericalPrimalLpScope
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.LpRoundingMode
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
    private var divingAttempts = 0L
    private var rensAttempts = 0L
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
        val model = source.problem
        if (model.numIntVars == 0 || stop()) return null
        val guide = incumbent?.first
        val standingVal = incumbent?.second
        var best: NumericalLinearWitness? = null

        fun adopt(candidate: NumericalLinearWitness?) {
            if (candidate != null && (best == null || candidate.value < checkNotNull(best).value)) {
                best = candidate
            }
        }

        // 1. Directed rounding (+ continuous LP completion when real variables are present).
        adopt(tryDirectedRounding(condition, ctx, primal, guide, stop, tryAccept))

        val needsImprovement = best == null || (standingVal != null && checkNotNull(best).value >= standingVal)
        val cutoffDouble = minOf(
            best?.value?.toDouble() ?: Double.POSITIVE_INFINITY,
            standingVal?.toDouble() ?: Double.POSITIVE_INFINITY,
        )

        // 2. RENS: fix already-integral integer columns and dive on fractional columns.
        if (needsImprovement && !stop() && (depth == 0 || rensAttempts++ % tuning.rensCadence == 0L)) {
            adopt(tryRens(condition, ctx, primal, guide, cutoffDouble, stop, tryAccept))
        }

        // 3. LP-guided diving.
        val stillNeeds = best == null || (standingVal != null && checkNotNull(best).value >= standingVal)
        if (stillNeeds && !stop() && (depth == 0 || divingAttempts++ % tuning.divingCadence == 0L)) {
            adopt(tryLpDiving(condition, ctx, primal, guide, stop, tryAccept))
        }

        // 4. RINS & Local Branching around standing incumbent.
        val activeGuide = best?.sample ?: guide
        val activeCutoff = minOf(
            best?.value?.toDouble() ?: Double.POSITIVE_INFINITY,
            standingVal?.toDouble() ?: Double.POSITIVE_INFINITY,
        )
        if (activeGuide != null && !stop()) {
            val beforeRins = best
            if (depth == 0 || rinsAttempts++ % tuning.rinsCadence == 0L) {
                adopt(tryRins(condition, ctx, primal, activeGuide, activeCutoff, stop, tryAccept))
            }
            if (best === beforeRins && !stop() &&
                localBranchingAttempts++ % tuning.localBranchingCadence == 0L
            ) {
                adopt(tryLocalBranching(condition, ctx, activeGuide, activeCutoff, stop, tryAccept))
            }
        }

        // 5. Root and periodic Feasibility Pump when no incumbent exists yet.
        val runPump = best == null && guide == null && !stop() && (
            (depth == 0 && !rootPumpAttempted) ||
                (depth > 0 && ++pumpAttempts % tuning.pumpPeriodicCadence == 0L)
            )
        if (runPump) {
            if (depth == 0) rootPumpAttempted = true
            adopt(tryFeasibilityPump(condition, ctx, primal, stop, tryAccept))
        }

        return best
    }

    @Suppress("LongParameterList")
    private fun tryDirectedRounding(
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        primal: DoubleArray,
        guide: Sample?,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        val modes = if (guide != null) {
            listOf(LpRoundingMode.NEAREST)
        } else {
            listOf(LpRoundingMode.NEAREST, LpRoundingMode.UP, LpRoundingMode.DOWN)
        }
        for (mode in modes) {
            if (stop()) return null
            val rounded = roundIntegerTargets(primal, ctx.box, mode) ?: continue
            // Fast check directly at the rounded point (sufficient for pure-integer models or slack rows).
            val directPoint = primal.copyOf()
            val nReal = source.problem.numRealVars
            for (id in rounded.indices) directPoint[nReal + id] = rounded[id].toDouble()
            tryAccept(directPoint, condition, ctx.box, ctx.rows, stop)?.let { return it }
            // When continuous variables exist, solve the fixed-integer continuous completion LP.
            if (nReal > 0 && !stop()) {
                completeContinuousAndOffer(rounded, condition, ctx, stop, tryAccept)?.let { return it }
            }
        }
        return null
    }

    @Suppress("LongParameterList")
    private fun tryLpDiving(
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        initialPrimal: DoubleArray,
        guide: Sample?,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        if (tuning.divingMaxSteps <= 0 || stop()) return null
        val basis = (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis
        return lp.withPrimalScope(ctx.rows, basis, stop) { scope ->
            diveInScope(scope, condition, ctx, initialPrimal, guide, tuning.divingMaxSteps, stop, tryAccept)
        }
    }

    @Suppress("LongParameterList")
    private fun tryRens(
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        primal: DoubleArray,
        guide: Sample?,
        cutoff: Double,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        val model = source.problem
        val nReal = model.numRealVars
        val nInt = model.numIntVars
        var unfixed = 0
        var fractional = 0
        val fixIds = IntArrayList()
        val fixVals = ArrayList<Long>()
        for (id in 0 until nInt) {
            if (isFixedInBox(id, ctx.box)) continue
            val v = primal.getOrElse(nReal + id) { continue }
            if (!v.isFinite()) continue
            unfixed++
            if (abs(v - round(v)) <= integralityTol) {
                val target = clampToBox(id, round(v).toLong(), ctx.box) ?: continue
                fixIds.add(id)
                fixVals.add(target)
            } else {
                fractional++
            }
        }
        if (unfixed == 0 || fractional == 0 || fixIds.isEmpty()) return null
        if (fixIds.size.toDouble() / unfixed.toDouble() < tuning.rensMinIntegralFraction) return null
        val basis = (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis
        return lp.withPrimalScope(ctx.rows, basis, stop) { scope ->
            val bounds = buildPinAssertions(scope, nReal, fixIds, fixVals)
            val sub = (scope.assertBoundsAndSolve(bounds, tuning.rensMaxSubLpIterations, stop) as? LpDiveStep.Optimal)
                ?.result ?: return@withPrimalScope null
            val subObj = sub.objective + ctx.offset.toDouble()
            if (cutoff.isFinite() && subObj.isFinite() && subObj >= cutoff - feasibilityTolerance) {
                return@withPrimalScope null
            }
            diveInScope(scope, condition, ctx, sub.primal, guide, tuning.divingMaxSteps, stop, tryAccept)
        }
    }

    @Suppress("LongParameterList")
    private fun tryRins(
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        primal: DoubleArray,
        guide: Sample,
        cutoff: Double,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        val model = source.problem
        val nReal = model.numRealVars
        val nInt = model.numIntVars
        var unfixed = 0
        var disagreed = 0
        val fixIds = IntArrayList()
        val fixVals = ArrayList<Long>()
        for (id in 0 until nInt) {
            if (isFixedInBox(id, ctx.box) || id !in guide.ints.indices) continue
            val v = primal.getOrElse(nReal + id) { continue }
            if (!v.isFinite()) continue
            val g = guide.ints[id]
            val clamped = clampToBox(id, g, ctx.box)
            unfixed++
            if (clamped == g && abs(v - g.toDouble()) <= rinsTol) {
                fixIds.add(id)
                fixVals.add(g)
            } else {
                disagreed++
            }
        }
        if (unfixed == 0 || disagreed == 0 || fixIds.isEmpty()) return null
        if (fixIds.size.toDouble() / unfixed.toDouble() < tuning.rinsMinAgreeFraction) return null
        val basis = (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis
        return lp.withPrimalScope(ctx.rows, basis, stop) { scope ->
            val bounds = buildPinAssertions(scope, nReal, fixIds, fixVals)
            val sub = (scope.assertBoundsAndSolve(bounds, tuning.rinsMaxSubLpIterations, stop) as? LpDiveStep.Optimal)
                ?.result ?: return@withPrimalScope null
            val subObj = sub.objective + ctx.offset.toDouble()
            if (cutoff.isFinite() && subObj.isFinite() && subObj >= cutoff - feasibilityTolerance) {
                return@withPrimalScope null
            }
            diveInScope(scope, condition, ctx, sub.primal, guide, tuning.divingMaxSteps, stop, tryAccept)
        }
    }

    @Suppress("LongParameterList")
    private fun tryLocalBranching(
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        guide: Sample,
        cutoff: Double,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        if (tuning.localBranchingMaxDiveSteps <= 0) return null
        val model = source.problem
        val nReal = model.numRealVars
        val nInt = model.numIntVars
        val cols = IntArrayList()
        val coeffs = IntArrayList()
        var onesCount = 0L
        for (id in 0 until nInt) {
            if (id !in guide.ints.indices) continue
            val lo = ctx.box.lower[id] ?: continue
            val hi = ctx.box.upper[id] ?: continue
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
        val basis = (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis
        return lp.withPrimalScope(ctx.rows, basis, stop) { scope ->
            val colArr = cols.toIntArray()
            val terms = ExactLpRowTerms.fromColumns(colArr) { idx -> ExactLpNumber.of(coeffs[idx].toLong()) }
            val rhs = ExactLpNumber.of(tuning.localBranchingRadius.toLong() - onesCount)
            val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
            val row = LpScopedRow(scope.takeRowId(), terms, rhs, slack, ExactLpRow(global = false))
            val sub = (
                scope.appendRowAndSolve(row, emptyList(), tuning.localBranchingMaxSubLpIterations, stop)
                    as? LpDiveStep.Optimal
                )?.result ?: return@withPrimalScope null
            val subObj = sub.objective + ctx.offset.toDouble()
            if (cutoff.isFinite() && subObj.isFinite() && subObj >= cutoff - feasibilityTolerance) {
                return@withPrimalScope null
            }
            diveInScope(scope, condition, ctx, sub.primal, guide, tuning.localBranchingMaxDiveSteps, stop, tryAccept)
        }
    }

    @Suppress("LongParameterList", "CyclomaticComplexMethod")
    private fun tryFeasibilityPump(
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        initialPrimal: DoubleArray,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        if (tuning.pumpRounds <= 0 || stop()) return null
        val model = source.problem
        val nReal = model.numRealVars
        val nInt = model.numIntVars
        val basis = (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis
        val seen = HashSet<String>()
        val rng = Random(randomSeed + pumpAttempts)
        var restarts = 0
        var primal = initialPrimal
        return lp.withPrimalScope(ctx.rows, basis, stop) { scope ->
            repeat(tuning.pumpRounds) {
                if (stop()) return@withPrimalScope null
                val targets = roundIntegerTargets(primal, ctx.box, LpRoundingMode.NEAREST)
                    ?: return@withPrimalScope null
                val key = targets.joinToString(",")
                if (!seen.add(key)) {
                    if (++restarts > tuning.pumpMaxRestarts) return@withPrimalScope null
                    val minFlipLong = tuning.pumpMinFlip.toLong()
                    val flips = saturatedAdd(minFlipLong, rng.nextLong(minFlipLong + 1L))
                        .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
                    perturbNumericalTargets(primal, targets, ctx.box, flips, rng)
                    seen.add(targets.joinToString(","))
                }
                // Check if rounded targets yield a feasible solution (directly or via continuous LP completion).
                val direct = primal.copyOf()
                for (id in 0 until nInt) direct[nReal + id] = targets[id].toDouble()
                tryAccept(direct, condition, ctx.box, ctx.rows, stop)?.let { return@withPrimalScope it }

                // Build L1-distance objective toward boundary integer targets.
                var anyCost = false
                val distCosts = List(nReal + nInt) { col ->
                    if (col < nReal) {
                        BigFraction.ZERO
                    } else {
                        val id = col - nReal
                        val lo = ctx.box.lower[id]?.numeratorLongOrNull()
                        val hi = ctx.box.upper[id]?.numeratorLongOrNull()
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
                if (!anyCost) return@withPrimalScope null
                val next = scope.solveDistanceObjective(distCosts, tuning.rinsMaxSubLpIterations, stop)
                    ?: return@withPrimalScope null
                primal = next.primal
                if (isAllIntegral(primal, nReal, nInt)) {
                    tryAccept(primal, condition, ctx.box, ctx.rows, stop)?.let { return@withPrimalScope it }
                }
            }
            null
        }
    }

    @Suppress("LongParameterList")
    private fun diveInScope(
        scope: NumericalPrimalLpScope,
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        initialPrimal: DoubleArray,
        guide: Sample?,
        maxSteps: Int,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        val model = source.problem
        val nReal = model.numRealVars
        val nInt = model.numIntVars
        var curPrimal = initialPrimal
        val pinned = BooleanArray(nInt) { isFixedInBox(it, ctx.box) }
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
            val target = clampToBox(bestId, targetRaw, ctx.box) ?: return null
            pinned[bestId] = true
            val side = ExactLpSide(ExactLpNumber.of(target))
            val bounds = listOf(
                LpBoundAssertion(nReal + bestId, false, side, scope.takeWitnessId(), scope.scopeDepth),
                LpBoundAssertion(nReal + bestId, true, side, scope.takeWitnessId(), scope.scopeDepth),
            )
            steps++
            when (val step = scope.assertBoundsAndSolve(bounds, tuning.divingStepIterations, stop)) {
                is LpDiveStep.Optimal -> {
                    curPrimal = step.result.primal
                    if (isAllIntegral(curPrimal, nReal, nInt)) {
                        tryAccept(curPrimal, condition, ctx.box, ctx.rows, stop)?.let { return it }
                    }
                }
                LpDiveStep.Infeasible -> return null
                LpDiveStep.Stopped -> break
            }
        }
        if (stop()) return null
        val rounded = roundIntegerTargets(curPrimal, ctx.box, LpRoundingMode.NEAREST) ?: return null
        val direct = curPrimal.copyOf()
        for (id in 0 until nInt) direct[nReal + id] = rounded[id].toDouble()
        tryAccept(direct, condition, ctx.box, ctx.rows, stop)?.let { return it }
        if (nReal > 0 && !stop()) {
            val remainingIds = IntArrayList()
            val remainingVals = ArrayList<Long>()
            for (id in 0 until nInt) {
                if (!pinned[id]) {
                    remainingIds.add(id)
                    remainingVals.add(rounded[id])
                }
            }
            if (remainingIds.isNotEmpty()) {
                val bounds = buildPinAssertions(scope, nReal, remainingIds, remainingVals)
                val step = scope.assertBoundsAndSolve(bounds, tuning.rinsMaxSubLpIterations, stop)
                if (step is LpDiveStep.Optimal) {
                    tryAccept(step.result.primal, condition, ctx.box, ctx.rows, stop)?.let { return it }
                }
            }
        }
        return null
    }

    @Suppress("LongParameterList")
    private fun completeContinuousAndOffer(
        targets: LongArray,
        condition: SourceCondition,
        ctx: NumericalLinearSearch.NodeLpContext,
        stop: ExecutionControl,
        tryAccept: NumericalOfferFn,
    ): NumericalLinearWitness? {
        val nReal = source.problem.numRealVars
        val basis = (ctx.solved as? NumericalLinearLpResult.Optimal)?.basis
        return lp.withPrimalScope(ctx.rows, basis, stop) { scope ->
            val bounds = ArrayList<LpBoundAssertion>(targets.size * 2)
            for (id in targets.indices) {
                if (isFixedInBox(id, ctx.box)) continue
                val side = ExactLpSide(ExactLpNumber.of(targets[id]))
                val col = nReal + id
                bounds.add(LpBoundAssertion(col, false, side, scope.takeWitnessId(), scope.scopeDepth))
                bounds.add(LpBoundAssertion(col, true, side, scope.takeWitnessId(), scope.scopeDepth))
            }
            val step = scope.assertBoundsAndSolve(bounds, tuning.rinsMaxSubLpIterations, stop)
            if (step is LpDiveStep.Optimal) {
                tryAccept(step.result.primal, condition, ctx.box, ctx.rows, stop)
            } else {
                null
            }
        }
    }

    private fun buildPinAssertions(
        scope: NumericalPrimalLpScope,
        nReal: Int,
        ids: IntArrayList,
        vals: List<Long>,
    ): List<LpBoundAssertion> {
        val out = ArrayList<LpBoundAssertion>(ids.size * 2)
        for (i in 0 until ids.size) {
            val col = nReal + ids[i]
            val side = ExactLpSide(ExactLpNumber.of(vals[i]))
            out.add(LpBoundAssertion(col, false, side, scope.takeWitnessId(), scope.scopeDepth))
            out.add(LpBoundAssertion(col, true, side, scope.takeWitnessId(), scope.scopeDepth))
        }
        return out
    }

    private fun roundIntegerTargets(
        primal: DoubleArray,
        box: NumericalLinearSearch.BranchBox,
        mode: LpRoundingMode,
    ): LongArray? {
        val nReal = source.problem.numRealVars
        val nInt = source.problem.numIntVars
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
        val nReal = source.problem.numRealVars
        val nInt = source.problem.numIntVars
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
        val order = if (fracIds.isEmpty()) {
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

    private fun isAllIntegral(primal: DoubleArray, nReal: Int, nInt: Int): Boolean {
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
