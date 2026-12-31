package com.eignex.klause.lp.primal

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round
import kotlin.random.Random

internal enum class LpRoundingMode {
    NEAREST,
    UP,
    DOWN,
    ;

    fun integerNear(value: Double): Double = when (this) {
        NEAREST -> round(value)
        UP -> ceil(value)
        DOWN -> floor(value)
    }
}

// The integer nearest to `value`; `guide` decides a tie.
internal fun nearestInteger(value: Double, guide: Long?, integralityTolerance: Double): Long {
    val below = floor(value)
    return if (guide != null && abs((value - below) - 0.5) <= integralityTolerance) {
        if (guide <= below.toLong()) below.toLong() else below.toLong() + 1L
    } else {
        round(value).toLong()
    }
}

internal fun pinnedDiscreteLeaf(session: PropagationSession): Sample? {
    if (session.checkSelectedProjection() != ComponentCheck.Feasible) return null
    return Sample.fromOwned(
        BooleanArray(session.problem.numBoolVars) { session.boolValue(it) ?: return null },
        LongArray(session.problem.numIntVars) {
            val domain = session.intDomain(it)
            if (!domain.isFixed) return null
            domain.min
        },
    )
}

// Pins most-confident discrete variables first with two-sided fallback through `probeInt`/`probeBool`, so a
// non-null result is a discrete search leaf. Continuous completion remains the caller's duty.
internal fun pinTowardLp(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    rounding: LpRoundingMode = LpRoundingMode.NEAREST,
    guide: Sample? = null,
    integralityTolerance: Double = lpIntegralityTolerance(),
    targetOf: (col: Int) -> Double?,
): Sample? {
    if (session.fixpointCancelled || session.probeCancelled) return null
    pinInOrder(problem.numIntVars, relaxation.intColOf, targetOf,
        unfixed = { !session.intDomain(it).isFixed },
        score = { abs(it - round(it)) },
        missing = Double.MAX_VALUE,
        descending = false,
    ) { v, target ->
        val domain = session.intDomain(v)
        val preferred = guide?.takeIf { v < it.numIntVars }?.intValue(v)
        if (!pinIntTowardLp(session, v, target, domain.min, domain.max, rounding, preferred, integralityTolerance) ||
            session.fixpointCancelled
        ) return null
    }
    pinInOrder(problem.numBoolVars, relaxation.boolColOf, targetOf,
        unfixed = { session.boolValue(it) == null },
        score = { abs(it - 0.5) },
        missing = -1.0,
        descending = true,
    ) { b, target ->
        val preferred = guide?.takeIf { b < it.numBoolVars }?.boolValue(b)
        val first = preferredBoolForRounding(target, rounding, preferred, integralityTolerance)
        if (!probeBoolWithFallback(session, b, first)) return null
    }
    return pinnedDiscreteLeaf(session)
}

@Suppress("LongParameterList")
private inline fun pinInOrder(
    count: Int,
    columns: IntArray,
    targetOf: (Int) -> Double?,
    unfixed: (Int) -> Boolean,
    score: (Double) -> Double,
    missing: Double,
    descending: Boolean,
    pin: (Int, Double?) -> Unit,
) {
    val variables = IntArrayList()
    val targets = DoubleArray(count) { Double.NaN }
    val scores = DoubleArray(count)
    for (v in 0 until count) {
        if (!unfixed(v)) continue
        val target = targetOf(columns[v])
        if (target != null) targets[v] = target
        scores[v] = target?.let(score) ?: missing
        variables.add(v)
    }
    val order = argsortBy(variables.size) { a, b ->
        val left = scores[variables[a]]
        val right = scores[variables[b]]
        if (descending) right.compareTo(left) else left.compareTo(right)
    }
    for (pos in order) {
        val v = variables[pos]
        if (unfixed(v)) pin(v, targets[v].takeUnless { it.isNaN() })
    }
}

private fun preferredBoolForRounding(
    target: Double?,
    rounding: LpRoundingMode,
    guideValue: Boolean?,
    integralityTolerance: Double,
): Boolean {
    if (target == null) return guideValue ?: false
    return when (rounding) {
        LpRoundingMode.NEAREST -> if (guideValue != null && abs(target - 0.5) <= integralityTolerance) {
            guideValue
        } else {
            target >= 0.5
        }
        LpRoundingMode.UP -> target > 0.0
        LpRoundingMode.DOWN -> target >= 1.0
    }
}

// A conflicting pin reverts before trying the other side of the LP value; interruption restores the last
// complete fixpoint and withholds the proposal.
@Suppress("LongParameterList")
internal fun pinIntTowardLp(
    session: PropagationSession,
    v: Int,
    lp: Double?,
    lo: Long,
    hi: Long,
    rounding: LpRoundingMode,
    guideValue: Long? = null,
    integralityTolerance: Double = lpIntegralityTolerance(),
): Boolean {
    if (lp == null) {
        val preferred = guideValue?.takeIf { it in lo..hi } ?: lo
        val result = session.probeInt(v, preferred) ?: return false
        if (result !is PropagationResult.Unsat) return true
        val alt = if (preferred != lo) lo else if (lo == 0L && hi == 1L) hi else return false
        return session.probeInt(v, alt).holds()
    }
    val target = when (rounding) {
        LpRoundingMode.NEAREST -> nearestInteger(lp, guideValue, integralityTolerance)
        LpRoundingMode.UP, LpRoundingMode.DOWN -> rounding.integerNear(lp).toLong()
    }
    val first = target.coerceIn(lo, hi)
    val result = session.probeInt(v, first) ?: return false
    if (result !is PropagationResult.Unsat) return true
    val second = when {
        lp >= first && first < hi -> first + 1L
        lp < first && first > lo -> first - 1L
        else -> first
    }
    if (second == first) return false
    return session.probeInt(v, second).holds()
}

internal fun pumpTargetKey(intTarget: LongArray, boolTarget: BooleanArray): String =
    intTarget.joinToString(",") + "|" + boolTarget.joinToString(",")

internal fun pumpColTarget(
    relaxation: LpRelaxation,
    intTarget: LongArray,
    boolTarget: BooleanArray,
    col: Int,
): Double? {
    if (col < 0 || col >= relaxation.colVarId.size) return null
    val v = relaxation.colVarId[col]
    if (v < 0 || relaxation.colRealId[col] >= 0) return null
    return if (relaxation.colIsBool[col]) {
        if (boolTarget[v]) 1.0 else 0.0
    } else {
        intTarget[v].toDouble()
    }
}

// +1*x for a target at the lower bound, -1*x at the upper bound, 0 for an interior integer target whose
// |x - t| is not linear. Null when no coordinate contributes.
internal fun buildPumpDistanceObjective(
    problem: Problem,
    relaxation: LpRelaxation,
    intTarget: LongArray,
    boolTarget: BooleanArray,
): LinearObjective? {
    var any = false
    val intCoef = LongArray(problem.numIntVars) { v ->
        if (relaxation.intColOf[v] < 0) return@LongArray 0L
        val d = problem.rootDomainOf(v)
        when {
            intTarget[v] <= d.min -> {
                any = true
                1L
            }
            intTarget[v] >= d.max -> {
                any = true
                -1L
            }
            else -> 0L
        }
    }
    val boolCoef = LongArray(problem.numBoolVars) { b ->
        if (relaxation.boolColOf[b] < 0) {
            0L
        } else {
            any = true
            if (boolTarget[b]) -1L else 1L
        }
    }
    return if (any) LinearObjective(boolWeights = boolCoef, intCoefficients = intCoef) else null
}

// Flips the most-fractional coordinates in place (a Boolean its bit, an integer the other rounding, clamped)
// so a cycled pump escapes; with none fractional, random live coordinates flip. Pure steering.
@Suppress("LongParameterList")
internal fun perturbPumpRounding(
    problem: Problem,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    intTarget: LongArray,
    boolTarget: BooleanArray,
    count: Int,
    rng: Random,
    integralityTolerance: Double = lpIntegralityTolerance(),
) {
    val cols = IntArrayList()
    val live = IntArrayList()
    val fracs = ArrayList<Double>()
    for (col in relaxation.colVarId.indices) {
        if (col >= primal.size || relaxation.colVarId[col] < 0 || relaxation.colRealId[col] >= 0 ||
            relaxation.model.fixed(col)
        ) continue
        val variable = relaxation.colVarId[col]
        if (!relaxation.colIsBool[col] && problem.rootDomainOf(variable).valueCount <= 1L) continue
        live.add(col)
        val t = pumpColTarget(relaxation, intTarget, boolTarget, col) ?: continue
        val f = abs(primal[col] - t)
        if (f > integralityTolerance) {
            cols.add(col)
            fracs.add(f)
        }
    }
    for (col in pumpFlips(live, cols, fracs, count, rng)) {
        val v = relaxation.colVarId[col]
        if (relaxation.colIsBool[col]) {
            boolTarget[v] = !boolTarget[v]
        } else {
            val d = problem.rootDomainOf(v)
            val cur = intTarget[v]
            intTarget[v] = when {
                primal[col] >= cur && cur < d.max -> cur + 1L
                cur > d.min -> cur - 1L
                cur < d.max -> cur + 1L
                else -> cur
            }
        }
    }
}

// The coordinates a cycled pump flips: the most fractional ones, or random live ones when none is fractional.
internal fun pumpFlips(
    live: IntArrayList,
    fractional: IntArrayList,
    fractions: List<Double>,
    count: Int,
    rng: Random,
): List<Int> = if (fractional.size == 0) {
    (0 until live.size).shuffled(rng).take(count).map { live[it] }
} else {
    (0 until fractional.size).sortedByDescending { fractions[it] }.take(count).map { fractional[it] }
}

// Feasibility pump rounds (Fischetti, Glover and Lodi, Math. Program. 104, 2005): alternate between an LP iterate and
// its integer rounding, perturbing a rounding seen before. `advance` leaves the caller with an accepted witness, or
// returns the iterate closest to the targets; a null from either step ends the pump.
@Suppress("LongParameterList")
internal inline fun <P : Any, R : Any> pumpRounds(
    initial: P,
    rounds: Int,
    maxRestarts: Int,
    minFlip: Int,
    randomSeed: Long,
    stop: ExecutionControl,
    roundedTargets: (step: Int, iterate: P) -> R?,
    keyOf: (R) -> String,
    perturb: (iterate: P, targets: R, flips: Int, rng: Random) -> Unit,
    advance: (iterate: P, targets: R) -> P?,
) {
    val seen = HashSet<String>()
    val rng = Random(randomSeed)
    var restarts = 0
    var iterate = initial
    for (step in 0 until rounds) {
        if (stop()) return
        val targets = roundedTargets(step, iterate) ?: return
        if (!seen.add(keyOf(targets))) {
            if (++restarts > maxRestarts) return
            val minFlipLong = minFlip.toLong()
            val flips = saturatedAdd(minFlipLong, rng.nextLong(minFlipLong + 1L))
                .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
            perturb(iterate, targets, flips, rng)
            seen.add(keyOf(targets))
        }
        iterate = advance(iterate, targets) ?: return
    }
}

// The finite pump shares the rounding and perturbation loop with numerical tree search.
@Suppress("LongParameterList")
internal inline fun finitePumpRounds(
    problem: Problem,
    initial: Pair<LpRelaxation, DoubleArray>,
    initialSeed: Sample? = null,
    rounds: Int,
    maxRestarts: Int,
    minFlip: Int,
    randomSeed: Long = 0L,
    integralityTolerance: Double = lpIntegralityTolerance(),
    stop: ExecutionControl,
    advance: (LpRelaxation, LongArray, BooleanArray) -> Pair<LpRelaxation, DoubleArray>?,
) {
    val seed = initialSeed?.takeIf {
        it.numIntVars == problem.numIntVars && it.numBoolVars == problem.numBoolVars
    }
    pumpRounds(
        initial, rounds, maxRestarts, minFlip, randomSeed, stop,
        roundedTargets = { step, (relaxation, primal) ->
            val intTarget = LongArray(problem.numIntVars) { v ->
                val col = relaxation.intColOf[v]
                val d = problem.rootDomainOf(v)
                if (step == 0 && seed != null) {
                    seed.intValue(v).coerceIn(d.min, d.max)
                } else if (col in 0 until primal.size) {
                    round(primal[col]).toLong().coerceIn(d.min, d.max)
                } else {
                    d.min
                }
            }
            val boolTarget = BooleanArray(problem.numBoolVars) { b ->
                val col = relaxation.boolColOf[b]
                if (step == 0 && seed != null) {
                    seed.boolValue(b)
                } else {
                    col in 0 until primal.size && primal[col] >= 0.5
                }
            }
            intTarget to boolTarget
        },
        keyOf = { (ints, bools) -> pumpTargetKey(ints, bools) },
        perturb = { (relaxation, primal), (ints, bools), flips, rng ->
            perturbPumpRounding(problem, relaxation, primal, ints, bools, flips, rng, integralityTolerance)
        },
    ) { (relaxation, _), (ints, bools) ->
        advance(relaxation, ints, bools)
    }
}

internal sealed interface LpDiveStep {
    data class Optimal(val result: FloatLpResult) : LpDiveStep
    data object Infeasible : LpDiveStep
    data object Stopped : LpDiveStep
}

// The CP session and restricted LP one scoped primal heuristic tightens, how it re-solves that LP and how it
// completes a discrete leaf. The caller owns pushing/popping `session` and the scoped LP around it.
internal class LpPrimalScope(
    val session: PropagationSession,
    val relaxation: LpRelaxation,
    val integralityTolerance: Double,
    val stop: ExecutionControl,
    val resolveLp: (iterationLimit: Int) -> LpDiveStep,
    val completeLeaf: (Sample) -> Sample?,
) {
    val problem get() = session.problem
    val tuning = LpPrimalTuning.DEFAULT

    fun halted(): Boolean = stop() || session.fixpointCancelled || session.probeCancelled

    fun completePinnedLeaf(): Sample? = pinnedDiscreteLeaf(session)?.let(completeLeaf)
}

// The rounds of a fractionality-guided dive: pin the coordinate closest to integral among those further than
// `integralityTolerance` from it, re-solve and repeat. `valueOf` answers NaN for a coordinate the dive must not pin.
// Returns the last LP point, or null when the search halted or the restricted LP is infeasible.
@Suppress("LongParameterList")
internal inline fun diveRounds(
    initial: DoubleArray,
    maxSteps: Int,
    coordinates: Int,
    integralityTolerance: Double,
    halted: () -> Boolean,
    valueOf: (point: DoubleArray, coordinate: Int) -> Double,
    pinAndSolve: (coordinate: Int, value: Double) -> LpDiveStep,
): DoubleArray? {
    var point = initial
    var steps = 0
    while (steps++ < maxSteps) {
        if (halted()) return null
        var closest = -1
        var closestDistance = Double.POSITIVE_INFINITY
        for (coordinate in 0 until coordinates) {
            val value = valueOf(point, coordinate)
            if (!value.isFinite()) continue
            val distance = abs(value - round(value))
            if (distance > integralityTolerance && distance < closestDistance) {
                closestDistance = distance
                closest = coordinate
            }
        }
        if (closest < 0) break
        when (val step = pinAndSolve(closest, valueOf(point, closest))) {
            is LpDiveStep.Optimal -> point = step.result.primal
            LpDiveStep.Infeasible -> return null
            LpDiveStep.Stopped -> break
        }
    }
    return if (halted()) null else point
}

// Fractionality-guided LP diving: iteratively fixes the most-confident fractional discrete column in `session`,
// forwards all CP-propagated bounds to the caller's scoped LP via `resolveLp`, and re-solves warm-started for a
// bounded number of steps before finishing any remaining discrete columns with `pinTowardLp`.
@Suppress("ReturnCount")
internal fun LpPrimalScope.runLpDiving(initialPrimal: DoubleArray, guide: Sample?): Sample? {
    val maxSteps = tuning.divingMaxSteps
    if (stop() || maxSteps <= 0) return null
    val last = diveRounds(
        initialPrimal, maxSteps, relaxation.colVarId.size, integralityTolerance,
        halted = ::halted,
        valueOf = { point, col ->
            val searched = col < point.size && relaxation.colVarId[col] >= 0 && relaxation.colRealId[col] < 0 &&
                relaxation.isUnfixed(col, session)
            if (searched) point[col] else Double.NaN
        },
    ) { col, value ->
        val pinned = pinColumnForDive(session, relaxation, col, value, guide, integralityTolerance)
        if (!pinned || session.fixpointCancelled || session.probeCancelled) return null
        if (allDiscreteFixed(problem, session)) return completePinnedLeaf()
        val step = resolveLp(tuning.divingStepIterations)
        if (step is LpDiveStep.Optimal && step.result.primal.isEmpty()) LpDiveStep.Stopped else step
    } ?: return null
    val leaf = pinTowardLp(problem, session, relaxation, LpRoundingMode.NEAREST, guide, integralityTolerance) { col ->
        last.getOrNull(col)?.takeIf { it.isFinite() }
    } ?: return null
    return completeLeaf(leaf)
}

private fun pinColumnForDive(
    session: PropagationSession,
    relaxation: LpRelaxation,
    col: Int,
    value: Double,
    guide: Sample?,
    integralityTolerance: Double,
): Boolean {
    val v = relaxation.colVarId[col]
    return if (relaxation.colIsBool[col]) {
        val g = if (guide != null && v in 0 until guide.numBoolVars) guide.boolValue(v) else null
        val pref = preferredBoolForRounding(value, LpRoundingMode.NEAREST, g, integralityTolerance)
        probeBoolWithFallback(session, v, pref)
    } else {
        val dom = session.intDomain(v)
        val g = if (guide != null && v in 0 until guide.numIntVars) guide.intValue(v) else null
        pinIntTowardLp(session, v, value, dom.min, dom.max, LpRoundingMode.NEAREST, g, integralityTolerance)
    }
}

// The restricted LP's result while its bound can still beat `cutoff`; null when it cannot or the LP stopped short.
internal fun LpDiveStep.resultBelow(cutoff: Double, objectiveConstant: Double, tolerance: Double): FloatLpResult? {
    val result = (this as? LpDiveStep.Optimal)?.result ?: return null
    val objective = result.objective + objectiveConstant
    val pruned = cutoff.isFinite() && objective.isFinite() && objective >= cutoff - tolerance
    return if (pruned) null else result
}

// Relaxation Enforced Neighborhood Search (Berthold, Math. Program. Comput. 6, 2014).
// Keep the integral coordinates of the root optimum and dive from the restricted optimum.
@Suppress("ReturnCount")
internal fun LpPrimalScope.runLpRens(primal: DoubleArray, guide: Sample?): Sample? {
    if (halted()) return null
    val count = minOf(primal.size, relaxation.colVarId.size)
    val columns = neighborhood(count, tuning.rensMinIntegralFraction) { col ->
        val x = primal[col]
        if (relaxation.colVarId[col] < 0 || relaxation.colRealId[col] >= 0 ||
            !x.isFinite() || !relaxation.isUnfixed(col, session)
        ) null else abs(x - round(x)) <= integralityTolerance
    } ?: return null
    for (i in 0 until columns.size) {
        if (halted()) return null
        val col = columns[i]
        val v = relaxation.colVarId[col]
        val target = round(primal[col]).toLong()
        val holds = if (relaxation.colIsBool[col]) {
            val want = target != 0L
            when (val current = session.boolValue(v)) {
                null -> session.probeBool(v, want).holds()
                else -> current == want
            }
        } else {
            val dom = session.intDomain(v)
            when {
                !dom.contains(target) -> false
                dom.isFixed -> true
                else -> session.probeInt(v, target).holds()
            }
        }
        if (!holds) return null
    }
    if (allDiscreteFixed(problem, session)) return completePinnedLeaf()
    val restricted = resolveLp(tuning.rensMaxSubLpIterations) as? LpDiveStep.Optimal ?: return null
    return runLpDiving(restricted.result.primal, guide)
}

internal fun binaryValue(value: Long): Boolean? = when (value) {
    0L -> false
    1L -> true
    else -> null
}

// The local branching row over the binary `columns`, or null when there are too few of them. `guideOf` answers null for
// a column outside the neighborhood.
internal inline fun hammingBallRow(
    rowId: Long,
    columns: IntRange,
    tuning: LpPrimalTuning,
    guideOf: (col: Int) -> Boolean?,
): LpScopedRow? {
    val cols = IntArrayList()
    val coeffs = IntArrayList()
    var onesCount = 0L
    for (col in columns) {
        val guideIsOne = guideOf(col) ?: continue
        cols.add(col)
        coeffs.add(if (guideIsOne) -1 else 1)
        if (guideIsOne) onesCount++
    }
    if (cols.size < tuning.localBranchingMinBinaryCount) return null
    val terms = ExactLpRowTerms.fromColumns(cols.toIntArray()) { idx -> ExactLpNumber.of(coeffs[idx].toLong()) }
    val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
    val rhs = ExactLpNumber.of(tuning.localBranchingRadius.toLong() - onesCount)
    return LpScopedRow(rowId, terms, rhs, slack, ExactLpRow(global = false))
}

// The coordinates below `count` that `joins` accepts, or null when none or all of them join or fewer than
// `minFraction` do. `joins` answers null for a coordinate that does not count.
internal inline fun neighborhood(count: Int, minFraction: Double, joins: (Int) -> Boolean?): IntArrayList? {
    var unfixedCount = 0
    val joined = IntArrayList()
    for (coordinate in 0 until count) {
        val accepted = joins(coordinate) ?: continue
        unfixedCount++
        if (accepted) joined.add(coordinate)
    }
    if (joined.size == 0 || joined.size == unfixedCount) return null
    return if (joined.size.toDouble() / unfixedCount.toDouble() < minFraction) null else joined
}

private fun probeBoolWithFallback(session: PropagationSession, v: Int, pref: Boolean): Boolean {
    val first = session.probeBool(v, pref) ?: return false
    if (first !is PropagationResult.Unsat) return true
    return session.probeBool(v, !pref).holds()
}

private fun PropagationResult?.holds(): Boolean = this != null && this !is PropagationResult.Unsat

private fun LpRelaxation.isUnfixed(col: Int, session: PropagationSession): Boolean {
    val v = colVarId[col]
    return if (colIsBool[col]) session.boolValue(v) == null else !session.intDomain(v).isFixed
}

private fun allDiscreteFixed(problem: Problem, session: PropagationSession): Boolean {
    for (b in 0 until problem.numBoolVars) {
        if (session.boolValue(b) == null) return false
    }
    for (i in 0 until problem.numIntVars) {
        if (!session.intDomain(i).isFixed) return false
    }
    return true
}
