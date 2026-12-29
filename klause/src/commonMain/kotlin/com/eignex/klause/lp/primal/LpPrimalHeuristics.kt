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

internal fun snapshotDiscreteAssignment(session: PropagationSession): Sample = Sample.fromOwned(
    BooleanArray(session.problem.numBoolVars) { session.boolValue(it) ?: false },
    LongArray(session.problem.numIntVars) { session.intDomain(it).min },
)

internal fun pinnedDiscreteLeaf(session: PropagationSession): Sample? =
    if (session.checkSelectedProjection() == ComponentCheck.Feasible) snapshotDiscreteAssignment(session) else null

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
    if (!pinUnfixedIntsTowardLp(problem, session, relaxation, rounding, guide, integralityTolerance, targetOf)) {
        return null
    }
    if (!pinUnfixedBoolsTowardLp(problem, session, relaxation, rounding, guide, integralityTolerance, targetOf)) {
        return null
    }
    return pinnedDiscreteLeaf(session)
}

@Suppress("LongParameterList")
private fun pinUnfixedIntsTowardLp(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    rounding: LpRoundingMode,
    guide: Sample?,
    integralityTolerance: Double,
    targetOf: (col: Int) -> Double?,
): Boolean {
    val unfixed = IntArrayList()
    val targets = DoubleArray(problem.numIntVars) { Double.NaN }
    val scores = DoubleArray(problem.numIntVars)
    for (v in 0 until problem.numIntVars) {
        val d = session.intDomain(v)
        if (d.min == d.max) continue
        val t = targetOf(relaxation.intColOf[v])
        if (t != null) {
            targets[v] = t
            scores[v] = abs(t - round(t))
        } else {
            scores[v] = Double.MAX_VALUE
        }
        unfixed.add(v)
    }
    val guideIntCount = guide?.numIntVars ?: 0
    val order = argsortBy(unfixed.size) { a, b -> scores[unfixed[a]].compareTo(scores[unfixed[b]]) }
    for (pos in order) {
        val v = unfixed[pos]
        val d = session.intDomain(v)
        if (d.min == d.max) continue
        val t = targets[v].takeUnless { it.isNaN() }
        val guideVal = if (guide != null && v in 0 until guideIntCount) guide.intValue(v) else null
        if (!pinIntTowardLp(session, v, t, d.min, d.max, rounding, guideVal, integralityTolerance)) return false
        if (session.fixpointCancelled) return false
    }
    return true
}

@Suppress("LongParameterList")
private fun pinUnfixedBoolsTowardLp(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    rounding: LpRoundingMode,
    guide: Sample?,
    integralityTolerance: Double,
    targetOf: (col: Int) -> Double?,
): Boolean {
    val unfixed = IntArrayList()
    val targets = DoubleArray(problem.numBoolVars) { Double.NaN }
    val scores = DoubleArray(problem.numBoolVars)
    for (b in 0 until problem.numBoolVars) {
        if (session.boolValue(b) != null) continue
        val t = targetOf(relaxation.boolColOf[b])
        if (t != null) {
            targets[b] = t
            scores[b] = abs(t - 0.5)
        } else {
            scores[b] = -1.0
        }
        unfixed.add(b)
    }
    val guideBoolCount = guide?.numBoolVars ?: 0
    val order = argsortBy(unfixed.size) { a, b -> scores[unfixed[b]].compareTo(scores[unfixed[a]]) }
    for (pos in order) {
        val b = unfixed[pos]
        if (session.boolValue(b) != null) continue
        val t = targets[b].takeUnless { it.isNaN() }
        val guideVal = if (guide != null && b in 0 until guideBoolCount) guide.boolValue(b) else null
        val first = preferredBoolForRounding(t, rounding, guideVal, integralityTolerance)
        if (!probeBoolWithFallback(session, b, first)) return false
    }
    return true
}

// Solution-guided crossover: fixes discrete LP columns closest to `guide` first (adopting `guide` when within
// 0.5 of the LP coordinate) and moves disagreeing columns toward the LP rounding with fallback to `guide`.
@Suppress("ReturnCount")
internal fun pinGuidedCrossover(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    guide: Sample,
    stop: ExecutionControl,
): Sample? {
    if (stop() || session.fixpointCancelled || session.probeCancelled) return null
    val cols = IntArrayList()
    val limit = minOf(primal.size, relaxation.colVarId.size)
    for (col in 0 until limit) {
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0 || !primal[col].isFinite()) continue
        if (relaxation.isUnfixed(col, session)) cols.add(col)
    }
    val guideBoolCount = guide.numBoolVars
    val guideIntCount = guide.numIntVars
    val distToGuide = DoubleArray(cols.size) { i ->
        val col = cols[i]
        val v = relaxation.colVarId[col]
        val x = primal[col]
        val g = if (relaxation.colIsBool[col]) {
            if (v in 0 until guideBoolCount && guide.boolValue(v)) 1.0 else 0.0
        } else {
            if (v in 0 until guideIntCount) guide.intValue(v).toDouble() else x
        }
        abs(x - g)
    }
    val order = argsortBy(cols.size) { a, b -> distToGuide[a].compareTo(distToGuide[b]) }
    for (pos in order) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        val col = cols[pos]
        if (!pinCrossoverColumn(session, relaxation, col, primal[col], distToGuide[pos] < 0.5, guide)) return null
    }
    return pinRemainingGuidedVars(problem, session, guide, stop)
}

@Suppress("LongParameterList")
private fun pinCrossoverColumn(
    session: PropagationSession,
    relaxation: LpRelaxation,
    col: Int,
    x: Double,
    agreesWithGuide: Boolean,
    guide: Sample,
): Boolean {
    val v = relaxation.colVarId[col]
    if (relaxation.colIsBool[col]) {
        if (session.boolValue(v) != null) return true
        val guideVal = if (v in 0 until guide.numBoolVars) guide.boolValue(v) else (x >= 0.5)
        return probeBoolWithFallback(session, v, if (agreesWithGuide) guideVal else (x >= 0.5))
    }
    val dom = session.intDomain(v)
    if (dom.isFixed) return true
    val lpTarget = round(x).toLong().coerceIn(dom.min, dom.max)
    val guideTarget = if (v in 0 until guide.numIntVars) guide.intValue(v).coerceIn(dom.min, dom.max) else lpTarget
    val firstRaw = if (agreesWithGuide) guideTarget else lpTarget
    val secondRaw = if (agreesWithGuide) lpTarget else guideTarget
    val first = if (dom.contains(firstRaw)) firstRaw else dom.min
    val second = when {
        secondRaw != first && dom.contains(secondRaw) -> secondRaw
        x >= first -> first + 1L
        else -> first - 1L
    }
    val r1 = session.probeInt(v, first) ?: return false
    if (r1 !is PropagationResult.Unsat) return true
    if (second == first || !dom.contains(second)) return false
    return session.probeInt(v, second).holds()
}

private fun pinRemainingGuidedVars(
    problem: Problem,
    session: PropagationSession,
    guide: Sample,
    stop: ExecutionControl,
): Sample? {
    val guideBoolCount = guide.numBoolVars
    for (b in 0 until problem.numBoolVars) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        if (session.boolValue(b) != null) continue
        val pref = b in 0 until guideBoolCount && guide.boolValue(b)
        if (!probeBoolWithFallback(session, b, pref)) return null
    }
    val guideIntCount = guide.numIntVars
    for (i in 0 until problem.numIntVars) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        val dom = session.intDomain(i)
        if (dom.isFixed) continue
        val g = if (i in 0 until guideIntCount) guide.intValue(i) else dom.min
        val first = if (dom.contains(g)) g else dom.min
        val r1 = session.probeInt(i, first) ?: return null
        if (r1 is PropagationResult.Unsat) {
            val alt = if (first == dom.min) dom.max else dom.min
            if (alt == first) return null
            val r2 = session.probeInt(i, alt) ?: return null
            if (r2 is PropagationResult.Unsat) return null
        }
    }
    return pinnedDiscreteLeaf(session)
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

internal sealed interface PumpPinOutcome<out T> {
    data class Accepted<T>(val value: T) : PumpPinOutcome<T>
    data object Continue : PumpPinOutcome<Nothing>
    data object Stop : PumpPinOutcome<Nothing>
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

// The pump over a finite relaxation, re-solving under the L1-distance objective toward the rounding. Callers supply the
// distance re-solve and the pinning, so each keeps its own work accounting, components and witness checks.
@Suppress("LongParameterList")
internal fun <T> runFeasibilityPump(
    problem: Problem,
    initialRelaxation: LpRelaxation,
    initialPrimal: DoubleArray,
    initialSeed: Sample? = null,
    rounds: Int,
    maxRestarts: Int,
    minFlip: Int,
    randomSeed: Long = 0L,
    integralityTolerance: Double = lpIntegralityTolerance(),
    stop: ExecutionControl,
    solveDistanceLp: (LinearObjective, ExecutionControl) -> Pair<LpRelaxation, DoubleArray>?,
    tryPinAndAccept: (LpRelaxation, LongArray, BooleanArray, ExecutionControl) -> PumpPinOutcome<T>,
): T? {
    val seed = initialSeed?.takeIf {
        it.numIntVars == problem.numIntVars && it.numBoolVars == problem.numBoolVars
    }
    pumpRounds(
        initialRelaxation to initialPrimal, rounds, maxRestarts, minFlip, randomSeed, stop,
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
        when (val pin = tryPinAndAccept(relaxation, ints, bools, stop)) {
            is PumpPinOutcome.Accepted -> return pin.value
            PumpPinOutcome.Stop -> return null
            PumpPinOutcome.Continue -> Unit
        }
        if (stop()) return null
        val distance = buildPumpDistanceObjective(problem, relaxation, ints, bools) ?: return null
        solveDistanceLp(distance, stop)
    }
    return null
}

internal sealed interface LpDiveStep {
    data class Optimal(val result: FloatLpResult) : LpDiveStep
    data object Infeasible : LpDiveStep
    data object Stopped : LpDiveStep
}

// The CP session and restricted LP one scoped primal heuristic tightens, how it re-solves that LP and how it
// completes a discrete leaf. The caller owns pushing/popping `session` and the scoped LP around it.
internal class LpPrimalScope<T>(
    val problem: Problem,
    val session: PropagationSession,
    val relaxation: LpRelaxation,
    val objectiveConstant: Double,
    val objectiveClosureTolerance: Double,
    val integralityTolerance: Double,
    val tuning: LpPrimalTuning,
    val stop: ExecutionControl,
    val resolveLp: (iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
    val completeLeaf: (stop: ExecutionControl) -> T?,
)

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
internal fun <T> LpPrimalScope<T>.runLpDiving(initialPrimal: DoubleArray, guide: Sample?, maxSteps: Int): T? {
    if (stop() || maxSteps <= 0) return null
    val last = diveRounds(
        initialPrimal, maxSteps, relaxation.colVarId.size, integralityTolerance,
        halted = { stop() || session.fixpointCancelled || session.probeCancelled },
        valueOf = { point, col ->
            val searched = col < point.size && relaxation.colVarId[col] >= 0 && relaxation.colRealId[col] < 0 &&
                relaxation.isUnfixed(col, session)
            if (searched) point[col] else Double.NaN
        },
    ) { col, value ->
        val pinned = pinColumnForDive(session, relaxation, col, value, guide, integralityTolerance)
        if (!pinned || session.fixpointCancelled || session.probeCancelled) return null
        if (allDiscreteFixed(problem, session)) return completePinnedLeaf()
        val step = resolveLp(tuning.divingStepIterations, stop)
        if (step is LpDiveStep.Optimal && step.result.primal.isEmpty()) LpDiveStep.Stopped else step
    } ?: return null
    val leaf = pinTowardLp(problem, session, relaxation, LpRoundingMode.NEAREST, guide, integralityTolerance) { col ->
        last.getOrNull(col)?.takeIf { it.isFinite() }
    } ?: return null
    return if (leaf.numIntVars == problem.numIntVars) completeLeaf(stop) else null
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

private fun <T> LpPrimalScope<T>.diveBelow(cutoff: Double, step: LpDiveStep, guide: Sample?, maxSteps: Int): T? {
    val restricted = step.resultBelow(cutoff, objectiveConstant, objectiveClosureTolerance) ?: return null
    return runLpDiving(restricted.primal, guide, maxSteps)
}

// Relaxation Induced Neighborhood Search (Danna, Rothberg and Le Pape, Math. Program. 102, 2005):
// fixes unfixed discrete LP columns whose relaxation coordinate agrees with `guide`, re-solves the restricted
// sub-LP, prunes immediately if the restricted bound cannot beat `cutoff`, and dives on the remaining
// disagreeing neighborhood.
@Suppress("ReturnCount")
internal fun <T> LpPrimalScope<T>.runLpRins(
    primal: DoubleArray,
    guide: Sample,
    cutoff: Double,
    agreementTolerance: Double,
): T? {
    if (stop() || session.fixpointCancelled || session.probeCancelled) return null
    val agreeing = discreteNeighborhood(primal, tuning.rinsMinAgreeFraction) { col, v, x ->
        columnAgreesWithGuide(session, relaxation.colIsBool[col], v, x, guide, agreementTolerance)
    } ?: return null
    return fixAndDive(agreeing, guide, cutoff, tuning.rinsMaxSubLpIterations) { col, v ->
        if (!relaxation.colIsBool[col]) guide.intValue(v) else if (guide.boolValue(v)) 1L else 0L
    }
}

// Relaxation Enforced Neighborhood Search (Berthold, Math. Program. Comput. 6, 2014):
// fixes unfixed discrete LP columns already integral in the node LP relaxation when at least
// `tuning.rensMinIntegralFraction` qualify, re-solves the restricted sub-LP, prunes if the restricted
// bound cannot beat `cutoff`, and dives on the remaining fractional columns.
@Suppress("ReturnCount")
internal fun <T> LpPrimalScope<T>.runLpRens(primal: DoubleArray, guide: Sample?, cutoff: Double): T? {
    if (stop() || session.fixpointCancelled || session.probeCancelled) return null
    val integral = discreteNeighborhood(primal, tuning.rensMinIntegralFraction) { col, _, x ->
        if (relaxation.isUnfixed(col, session)) abs(x - round(x)) <= integralityTolerance else null
    } ?: return null
    return fixAndDive(integral, guide, cutoff, tuning.rensMaxSubLpIterations) { col, _ ->
        round(primal[col]).toLong()
    }
}

// Local Branching (Fischetti and Lodi, Math. Program. 98, 2003): appends a scoped Hamming-distance constraint
// `Σ_{g_j=0} x_j + Σ_{g_j=1} (1 - x_j) <= radius` around `guide` over unfixed binary discrete columns,
// re-solves the restricted LP, prunes on `cutoff`, and dives inside the neighborhood.
internal fun <T> LpPrimalScope<T>.runLocalBranching(
    guide: Sample,
    cutoff: Double,
    rowId: Long,
    resolveWithRow: (row: LpScopedRow, iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
): T? {
    if (stop() || session.fixpointCancelled || session.probeCancelled || tuning.localBranchingMaxDiveSteps <= 0) {
        return null
    }
    val row = hammingBallRow(rowId, relaxation.colVarId.indices, tuning) { col ->
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0) {
            null
        } else if (relaxation.colIsBool[col]) {
            if (session.boolValue(v) != null || v !in 0 until guide.numBoolVars) null else guide.boolValue(v)
        } else {
            val dom = session.intDomain(v)
            val binary = !dom.isFixed && dom.min == 0L && dom.max == 1L && v in 0 until guide.numIntVars
            if (binary) binaryValue(guide.intValue(v)) else null
        }
    } ?: return null
    val step = resolveWithRow(row, tuning.localBranchingMaxSubLpIterations, stop)
    return diveBelow(cutoff, step, guide, tuning.localBranchingMaxDiveSteps)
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

private inline fun LpPrimalScope<*>.discreteNeighborhood(
    primal: DoubleArray,
    minFraction: Double,
    joins: (col: Int, varId: Int, value: Double) -> Boolean?,
): IntArrayList? = neighborhood(minOf(primal.size, relaxation.colVarId.size), minFraction) { col ->
    val v = relaxation.colVarId[col]
    if (v < 0 || relaxation.colRealId[col] >= 0 || !primal[col].isFinite()) null else joins(col, v, primal[col])
}

// A Boolean column's target is 0 for false and anything else for true.
@Suppress("ReturnCount")
private inline fun <T> LpPrimalScope<T>.fixAndDive(
    columns: IntArrayList,
    guide: Sample?,
    cutoff: Double,
    subLpIterations: Int,
    targetOf: (col: Int, varId: Int) -> Long,
): T? {
    for (i in 0 until columns.size) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        val col = columns[i]
        val v = relaxation.colVarId[col]
        val target = targetOf(col, v)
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
    return diveBelow(cutoff, resolveLp(subLpIterations, stop), guide, tuning.divingMaxSteps)
}

private fun <T> LpPrimalScope<T>.completePinnedLeaf(): T? =
    if (pinnedDiscreteLeaf(session) != null) completeLeaf(stop) else null

@Suppress("LongParameterList")
private fun columnAgreesWithGuide(
    session: PropagationSession,
    isBool: Boolean,
    varId: Int,
    lpValue: Double,
    guide: Sample,
    agreementTolerance: Double,
): Boolean? {
    if (isBool) {
        if (session.boolValue(varId) != null || varId !in 0 until guide.numBoolVars) return null
        val g = if (guide.boolValue(varId)) 1.0 else 0.0
        return abs(lpValue - g) <= agreementTolerance
    }
    val dom = session.intDomain(varId)
    if (dom.isFixed || varId !in 0 until guide.numIntVars) return null
    val g = guide.intValue(varId)
    return g in dom.min..dom.max && dom.contains(g) && abs(lpValue - g.toDouble()) <= agreementTolerance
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

internal fun allDiscreteFixed(problem: Problem, session: PropagationSession): Boolean {
    for (b in 0 until problem.numBoolVars) {
        if (session.boolValue(b) == null) return false
    }
    for (i in 0 until problem.numIntVars) {
        if (!session.intDomain(i).isFixed) return false
    }
    return true
}
