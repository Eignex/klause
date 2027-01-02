package com.eignex.klause.lp.primal

import com.eignex.klause.InternalKlauseApi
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
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round
import kotlin.random.Random

@InternalKlauseApi
enum class LpRoundingMode {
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
@InternalKlauseApi
fun nearestInteger(value: Double, guide: Long?, integralityTolerance: Double): Long {
    val below = floor(value)
    return if (guide != null && abs((value - below) - 0.5) <= integralityTolerance) {
        if (guide <= below.toLong()) below.toLong() else below.toLong() + 1L
    } else {
        round(value).toLong()
    }
}

@InternalKlauseApi
fun pumpTargetKey(intTarget: LongArray, boolTarget: BooleanArray): String =
    intTarget.joinToString(",") + "|" + boolTarget.joinToString(",")

@InternalKlauseApi
fun pumpColTarget(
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
@InternalKlauseApi
fun buildPumpDistanceObjective(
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
@InternalKlauseApi
@Suppress("LongParameterList")
fun perturbPumpRounding(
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
@InternalKlauseApi
fun pumpFlips(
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
@InternalKlauseApi
@Suppress("LongParameterList")
inline fun <P : Any, R : Any> pumpRounds(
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

@InternalKlauseApi
sealed interface LpDiveStep {
    @InternalKlauseApi
    data class Optimal(val result: FloatLpResult) : LpDiveStep

    @InternalKlauseApi
    data object Infeasible : LpDiveStep

    @InternalKlauseApi
    data object Stopped : LpDiveStep
}

// The rounds of a fractionality-guided dive: pin the coordinate closest to integral among those further than
// `integralityTolerance` from it, re-solve and repeat. `valueOf` answers NaN for a coordinate the dive must not pin.
// Returns the last LP point, or null when the search halted or the restricted LP is infeasible.
@InternalKlauseApi
@Suppress("LongParameterList")
inline fun diveRounds(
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

// The restricted LP's result while its bound can still beat `cutoff`; null when it cannot or the LP stopped short.
@InternalKlauseApi
fun LpDiveStep.resultBelow(cutoff: Double, objectiveConstant: Double, tolerance: Double): FloatLpResult? {
    val result = (this as? LpDiveStep.Optimal)?.result ?: return null
    val objective = result.objective + objectiveConstant
    val pruned = cutoff.isFinite() && objective.isFinite() && objective >= cutoff - tolerance
    return if (pruned) null else result
}

@InternalKlauseApi
fun binaryValue(value: Long): Boolean? = when (value) {
    0L -> false
    1L -> true
    else -> null
}

// The local branching row over the binary `columns`, or null when there are too few of them. `guideOf` answers null for
// a column outside the neighborhood.
@InternalKlauseApi
inline fun hammingBallRow(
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
@InternalKlauseApi
inline fun neighborhood(count: Int, minFraction: Double, joins: (Int) -> Boolean?): IntArrayList? {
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
