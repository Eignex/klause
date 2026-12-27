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

internal enum class LpRoundingMode { NEAREST, UP, DOWN }

internal fun snapshotDiscreteAssignment(session: PropagationSession): Sample = Sample(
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
    val order = argsortBy(unfixed.size) { a, b -> scores[unfixed[a]].compareTo(scores[unfixed[b]]) }
    for (pos in order) {
        val v = unfixed[pos]
        val d = session.intDomain(v)
        if (d.min == d.max) continue
        val t = targets[v].takeUnless { it.isNaN() }
        val guideVal = guide?.takeIf { v in it.ints.indices }?.ints?.get(v)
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
    val order = argsortBy(unfixed.size) { a, b -> scores[unfixed[b]].compareTo(scores[unfixed[a]]) }
    for (pos in order) {
        val b = unfixed[pos]
        if (session.boolValue(b) != null) continue
        val t = targets[b].takeUnless { it.isNaN() }
        val guideVal = guide?.takeIf { b in it.bools.indices }?.bools?.get(b)
        val first = preferredBoolForRounding(t, rounding, guideVal, integralityTolerance)
        val result = session.probeBool(b, first) ?: return false
        if (result !is PropagationResult.Unsat) continue
        val fallback = session.probeBool(b, !first) ?: return false
        if (fallback is PropagationResult.Unsat) return false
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
        val unfixed = if (relaxation.colIsBool[col]) session.boolValue(v) == null else !session.intDomain(v).isFixed
        if (unfixed) cols.add(col)
    }
    val distToGuide = DoubleArray(cols.size) { i ->
        val col = cols[i]
        val v = relaxation.colVarId[col]
        val x = primal[col]
        val g = if (relaxation.colIsBool[col]) {
            if (v in guide.bools.indices && guide.bools[v]) 1.0 else 0.0
        } else {
            if (v in guide.ints.indices) guide.ints[v].toDouble() else x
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
        val guideVal = if (v in guide.bools.indices) guide.bools[v] else (x >= 0.5)
        return probeBoolWithFallback(session, v, if (agreesWithGuide) guideVal else (x >= 0.5))
    }
    val dom = session.intDomain(v)
    if (dom.isFixed) return true
    val lpTarget = round(x).toLong().coerceIn(dom.min, dom.max)
    val guideTarget = if (v in guide.ints.indices) guide.ints[v].coerceIn(dom.min, dom.max) else lpTarget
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
    return session.probeInt(v, second)?.let { it !is PropagationResult.Unsat } ?: false
}

private fun pinRemainingGuidedVars(
    problem: Problem,
    session: PropagationSession,
    guide: Sample,
    stop: ExecutionControl,
): Sample? {
    for (b in 0 until problem.numBoolVars) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        if (session.boolValue(b) != null) continue
        val pref = b in guide.bools.indices && guide.bools[b]
        if (!probeBoolWithFallback(session, b, pref)) return null
    }
    for (i in 0 until problem.numIntVars) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        val dom = session.intDomain(i)
        if (dom.isFixed) continue
        val g = if (i in guide.ints.indices) guide.ints[i] else dom.min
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
        return session.probeInt(v, alt)?.let { it !is PropagationResult.Unsat } ?: false
    }
    val target = when (rounding) {
        LpRoundingMode.NEAREST -> {
            val fl = floor(lp)
            if (guideValue != null && abs((lp - fl) - 0.5) <= integralityTolerance) {
                val flLong = fl.toLong()
                if (guideValue <= flLong) flLong.toDouble() else (flLong + 1L).toDouble()
            } else {
                round(lp)
            }
        }
        LpRoundingMode.UP -> ceil(lp)
        LpRoundingMode.DOWN -> floor(lp)
    }
    val first = target.toLong().coerceIn(lo, hi)
    val result = session.probeInt(v, first) ?: return false
    if (result !is PropagationResult.Unsat) return true
    val second = when {
        lp >= first && first < hi -> first + 1L
        lp < first && first > lo -> first - 1L
        else -> first
    }
    if (second == first) return false
    return session.probeInt(v, second)?.let { it !is PropagationResult.Unsat } ?: false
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
    val order = if (cols.size == 0) {
        (0 until live.size).shuffled(rng).map { live[it] }
    } else {
        (0 until cols.size).sortedByDescending { fracs[it] }.map { cols[it] }
    }
    for (rank in 0 until minOf(count, order.size)) {
        val col = order[rank]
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

internal sealed interface PumpPinOutcome<out T> {
    data class Accepted<T>(val value: T) : PumpPinOutcome<T>
    data object Continue : PumpPinOutcome<Nothing>
    data object Stop : PumpPinOutcome<Nothing>
}

// Shared feasibility pump loop (Fischetti, Glover and Lodi, Math. Program. 104, 2005): alternates between an LP
// iterate and its integer rounding, re-solving under the L1-distance objective toward the rounding and perturbing
// on cycles. Callers supply the LP distance re-solve and pinning/acceptance callbacks so both `backtrack/lp` and
// `bnb` retain their own work accounting, component decomposition, and witness verification.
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
    var relaxation = initialRelaxation
    var primal = initialPrimal
    val seen = HashSet<String>()
    val rng = Random(randomSeed)
    var restarts = 0
    repeat(rounds) { step ->
        if (stop()) return null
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
        if (!seen.add(pumpTargetKey(intTarget, boolTarget))) {
            if (++restarts > maxRestarts) return null
            val minFlipLong = minFlip.toLong()
            val flips = saturatedAdd(minFlipLong, rng.nextLong(minFlipLong + 1L))
                .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
            perturbPumpRounding(problem, relaxation, primal, intTarget, boolTarget, flips, rng, integralityTolerance)
            seen.add(pumpTargetKey(intTarget, boolTarget))
        }
        when (val pin = tryPinAndAccept(relaxation, intTarget, boolTarget, stop)) {
            is PumpPinOutcome.Accepted -> return pin.value
            PumpPinOutcome.Stop -> return null
            PumpPinOutcome.Continue -> Unit
        }
        if (stop()) return null
        val distance = buildPumpDistanceObjective(problem, relaxation, intTarget, boolTarget) ?: return null
        val next = solveDistanceLp(distance, stop) ?: return null
        relaxation = next.first
        primal = next.second
    }
    return null
}

internal sealed interface LpDiveStep {
    data class Optimal(val result: FloatLpResult) : LpDiveStep
    data object Infeasible : LpDiveStep
    data object Stopped : LpDiveStep
}

// Fractionality-guided LP diving: iteratively fixes the most-confident fractional discrete column in `session`,
// forwards all CP-propagated bounds to the caller's scoped LP via `resolveLp`, and re-solves warm-started for a
// bounded number of steps before finishing any remaining discrete columns with `pinTowardLp`.
// Caller owns pushing/popping `session` and the scoped LP around this call.
@Suppress("LongParameterList", "ReturnCount")
internal fun <T> runLpDiving(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    initialPrimal: DoubleArray,
    guide: Sample?,
    integralityTolerance: Double,
    maxSteps: Int,
    stepIterations: Int,
    stop: ExecutionControl,
    resolveLp: (iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
    completeLeaf: (stop: ExecutionControl) -> T?,
): T? {
    if (stop() || maxSteps <= 0) return null
    var curPrimal = initialPrimal
    var steps = 0
    while (steps < maxSteps) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return null
        val col = mostConfidentFractionalColumn(session, relaxation, curPrimal, integralityTolerance)
        if (col < 0) break
        val pinned = pinColumnForDive(session, relaxation, col, curPrimal[col], guide, integralityTolerance)
        if (!pinned || session.fixpointCancelled || session.probeCancelled) return null
        steps++
        if (allDiscreteFixed(problem, session)) {
            return if (pinnedDiscreteLeaf(session) != null) completeLeaf(stop) else null
        }
        when (val next = resolveLp(stepIterations, stop)) {
            is LpDiveStep.Optimal -> {
                if (next.result.primal.isEmpty()) break
                curPrimal = next.result.primal
            }
            LpDiveStep.Infeasible -> return null
            LpDiveStep.Stopped -> break
        }
    }
    if (stop() || session.fixpointCancelled || session.probeCancelled) return null
    val leaf = pinTowardLp(problem, session, relaxation, LpRoundingMode.NEAREST, guide, integralityTolerance) { col ->
        curPrimal.getOrNull(col)?.takeIf { it.isFinite() }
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
        val g = guide?.takeIf { v in it.bools.indices }?.bools?.get(v)
        val pref = preferredBoolForRounding(value, LpRoundingMode.NEAREST, g, integralityTolerance)
        probeBoolWithFallback(session, v, pref)
    } else {
        val dom = session.intDomain(v)
        val g = guide?.takeIf { v in it.ints.indices }?.ints?.get(v)
        pinIntTowardLp(session, v, value, dom.min, dom.max, LpRoundingMode.NEAREST, g, integralityTolerance)
    }
}

// Relaxation Induced Neighborhood Search (Danna, Rothberg and Le Pape, Math. Program. 102, 2005):
// fixes unfixed discrete LP columns whose relaxation coordinate agrees with `guide`, re-solves the restricted
// sub-LP, prunes immediately if the restricted bound cannot beat `cutoff`, and dives on the remaining
// disagreeing neighborhood. Caller owns pushing/popping `session` and the scoped LP around this call.
@Suppress("LongParameterList", "ReturnCount")
internal fun <T> runLpRins(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    guide: Sample,
    cutoff: Double,
    objectiveConstant: Double,
    objectiveClosureTolerance: Double,
    agreementTolerance: Double,
    integralityTolerance: Double,
    tuning: LpPrimalTuning,
    stop: ExecutionControl,
    resolveLp: (iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
    completeLeaf: (stop: ExecutionControl) -> T?,
): T? {
    if (stop() || session.fixpointCancelled || session.probeCancelled) return null
    val agreeCols = collectRinsAgreeingColumns(
        session, relaxation, primal, guide, agreementTolerance, tuning.rinsMinAgreeFraction,
    ) ?: return null
    if (!pinRinsAgreeingColumns(session, relaxation, agreeCols, guide, stop)) return null
    if (allDiscreteFixed(problem, session)) {
        return if (pinnedDiscreteLeaf(session) != null) completeLeaf(stop) else null
    }
    val subLp = (resolveLp(tuning.rinsMaxSubLpIterations, stop) as? LpDiveStep.Optimal)?.result ?: return null
    val subObj = subLp.objective + objectiveConstant
    if (cutoff.isFinite() && subObj.isFinite() && subObj >= cutoff - objectiveClosureTolerance) {
        return null
    }
    return runLpDiving(
        problem = problem,
        session = session,
        relaxation = relaxation,
        initialPrimal = subLp.primal,
        guide = guide,
        integralityTolerance = integralityTolerance,
        maxSteps = tuning.divingMaxSteps,
        stepIterations = tuning.divingStepIterations,
        stop = stop,
        resolveLp = resolveLp,
        completeLeaf = completeLeaf,
    )
}

// Relaxation Enforced Neighborhood Search (Berthold, Math. Program. Comput. 6, 2014):
// fixes unfixed discrete LP columns already integral in the node LP relaxation when at least
// `tuning.rensMinIntegralFraction` qualify, re-solves the restricted sub-LP, prunes if the restricted
// bound cannot beat `cutoff`, and dives on the remaining fractional columns.
// Caller owns pushing/popping `session` and the scoped LP around this call.
@Suppress("LongParameterList", "ReturnCount")
internal fun <T> runLpRens(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    guide: Sample?,
    cutoff: Double,
    objectiveConstant: Double,
    objectiveClosureTolerance: Double,
    integralityTolerance: Double,
    tuning: LpPrimalTuning,
    stop: ExecutionControl,
    resolveLp: (iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
    completeLeaf: (stop: ExecutionControl) -> T?,
): T? {
    if (stop() || session.fixpointCancelled || session.probeCancelled) return null
    val integralCols = collectRensIntegralColumns(
        session, relaxation, primal, integralityTolerance, tuning.rensMinIntegralFraction,
    ) ?: return null
    if (!pinRensIntegralColumns(session, relaxation, integralCols, primal, stop)) return null
    if (allDiscreteFixed(problem, session)) {
        return if (pinnedDiscreteLeaf(session) != null) completeLeaf(stop) else null
    }
    val subLp = (resolveLp(tuning.rensMaxSubLpIterations, stop) as? LpDiveStep.Optimal)?.result ?: return null
    val subObj = subLp.objective + objectiveConstant
    if (cutoff.isFinite() && subObj.isFinite() && subObj >= cutoff - objectiveClosureTolerance) {
        return null
    }
    return runLpDiving(
        problem = problem,
        session = session,
        relaxation = relaxation,
        initialPrimal = subLp.primal,
        guide = guide,
        integralityTolerance = integralityTolerance,
        maxSteps = tuning.divingMaxSteps,
        stepIterations = tuning.divingStepIterations,
        stop = stop,
        resolveLp = resolveLp,
        completeLeaf = completeLeaf,
    )
}

// Local Branching (Fischetti and Lodi, Math. Program. 98, 2003): appends a scoped Hamming-distance constraint
// `Σ_{g_j=0} x_j + Σ_{g_j=1} (1 - x_j) <= radius` around `guide` over unfixed binary discrete columns,
// re-solves the restricted LP, prunes on `cutoff`, and dives inside the neighborhood.
// Caller owns pushing/popping `session` and the scoped LP around this call.
@Suppress("LongParameterList", "ReturnCount")
internal fun <T> runLocalBranching(
    problem: Problem,
    session: PropagationSession,
    relaxation: LpRelaxation,
    guide: Sample,
    cutoff: Double,
    objectiveConstant: Double,
    objectiveClosureTolerance: Double,
    integralityTolerance: Double,
    tuning: LpPrimalTuning,
    rowId: Long,
    stop: ExecutionControl,
    resolveWithRow: (row: LpScopedRow, iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
    resolveLp: (iterationLimit: Int, stop: ExecutionControl) -> LpDiveStep,
    completeLeaf: (stop: ExecutionControl) -> T?,
): T? {
    if (stop() || session.fixpointCancelled || session.probeCancelled || tuning.localBranchingMaxDiveSteps <= 0) {
        return null
    }
    val row = buildLocalBranchingRow(session, relaxation, guide, tuning, rowId) ?: return null
    val subLp = (resolveWithRow(row, tuning.localBranchingMaxSubLpIterations, stop) as? LpDiveStep.Optimal)?.result
        ?: return null
    val subObj = subLp.objective + objectiveConstant
    if (cutoff.isFinite() && subObj.isFinite() && subObj >= cutoff - objectiveClosureTolerance) {
        return null
    }
    return runLpDiving(
        problem = problem,
        session = session,
        relaxation = relaxation,
        initialPrimal = subLp.primal,
        guide = guide,
        integralityTolerance = integralityTolerance,
        maxSteps = tuning.localBranchingMaxDiveSteps,
        stepIterations = tuning.divingStepIterations,
        stop = stop,
        resolveLp = resolveLp,
        completeLeaf = completeLeaf,
    )
}

private fun buildLocalBranchingRow(
    session: PropagationSession,
    relaxation: LpRelaxation,
    guide: Sample,
    tuning: LpPrimalTuning,
    rowId: Long,
): LpScopedRow? {
    val cols = IntArrayList()
    val coeffs = IntArrayList()
    var onesCount = 0L
    for (col in relaxation.colVarId.indices) {
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0) continue
        val guideIsOne: Boolean
        if (relaxation.colIsBool[col]) {
            if (session.boolValue(v) != null || v !in guide.bools.indices) continue
            guideIsOne = guide.bools[v]
        } else {
            val dom = session.intDomain(v)
            if (dom.isFixed || dom.min != 0L || dom.max != 1L || v !in guide.ints.indices) continue
            val g = guide.ints[v]
            if (g != 0L && g != 1L) continue
            guideIsOne = g == 1L
        }
        cols.add(col)
        if (guideIsOne) {
            coeffs.add(-1)
            onesCount++
        } else {
            coeffs.add(1)
        }
    }
    if (cols.size < tuning.localBranchingMinBinaryCount) return null
    val colArr = cols.toIntArray()
    val terms = ExactLpRowTerms.fromColumns(colArr) { idx -> ExactLpNumber.of(coeffs[idx].toLong()) }
    val rhs = ExactLpNumber.of(tuning.localBranchingRadius.toLong() - onesCount)
    val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
    return LpScopedRow(rowId, terms, rhs, slack, ExactLpRow(global = false))
}

private fun collectRensIntegralColumns(
    session: PropagationSession,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    integralityTolerance: Double,
    minIntegralFraction: Double,
): IntArrayList? {
    val limit = minOf(primal.size, relaxation.colVarId.size)
    var unfixedCount = 0
    var fractionalCount = 0
    val integralCols = IntArrayList()
    for (col in 0 until limit) {
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0) continue
        val unfixed = if (relaxation.colIsBool[col]) session.boolValue(v) == null else !session.intDomain(v).isFixed
        if (!unfixed) continue
        val x = primal[col]
        if (!x.isFinite()) continue
        unfixedCount++
        if (abs(x - round(x)) <= integralityTolerance) {
            integralCols.add(col)
        } else {
            fractionalCount++
        }
    }
    if (fractionalCount == 0 || integralCols.size == 0 || unfixedCount == 0) return null
    if (integralCols.size.toDouble() / unfixedCount.toDouble() < minIntegralFraction) return null
    return integralCols
}

private fun pinRensIntegralColumns(
    session: PropagationSession,
    relaxation: LpRelaxation,
    integralCols: IntArrayList,
    primal: DoubleArray,
    stop: ExecutionControl,
): Boolean {
    for (i in 0 until integralCols.size) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return false
        val col = integralCols[i]
        val v = relaxation.colVarId[col]
        val target = round(primal[col]).toLong()
        val ok = if (relaxation.colIsBool[col]) {
            val want = target != 0L
            when (val cur = session.boolValue(v)) {
                null -> session.probeBool(v, want)?.let { it !is PropagationResult.Unsat } ?: false
                else -> cur == want
            }
        } else {
            val dom = session.intDomain(v)
            when {
                !dom.contains(target) -> false
                dom.isFixed -> dom.min == target
                else -> session.probeInt(v, target)?.let { it !is PropagationResult.Unsat } ?: false
            }
        }
        if (!ok) return false
    }
    return true
}

@Suppress("LongParameterList", "ReturnCount")
private fun collectRinsAgreeingColumns(
    session: PropagationSession,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    guide: Sample,
    agreementTolerance: Double,
    minAgreeFraction: Double,
): IntArrayList? {
    val limit = minOf(primal.size, relaxation.colVarId.size)
    var unfixedCount = 0
    var disagreedCount = 0
    val agreeCols = IntArrayList()
    for (col in 0 until limit) {
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0) continue
        val x = primal[col]
        if (!x.isFinite()) continue
        val agrees = columnAgreesWithGuide(session, relaxation.colIsBool[col], v, x, guide, agreementTolerance)
            ?: continue
        unfixedCount++
        if (agrees) agreeCols.add(col) else disagreedCount++
    }
    if (disagreedCount == 0 || agreeCols.size == 0 || unfixedCount == 0) return null
    if (agreeCols.size.toDouble() / unfixedCount.toDouble() < minAgreeFraction) return null
    return agreeCols
}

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
        if (session.boolValue(varId) != null || varId !in guide.bools.indices) return null
        val g = if (guide.bools[varId]) 1.0 else 0.0
        return abs(lpValue - g) <= agreementTolerance
    }
    val dom = session.intDomain(varId)
    if (dom.isFixed || varId !in guide.ints.indices) return null
    val g = guide.ints[varId]
    return g in dom.min..dom.max && dom.contains(g) && abs(lpValue - g.toDouble()) <= agreementTolerance
}

private fun pinRinsAgreeingColumns(
    session: PropagationSession,
    relaxation: LpRelaxation,
    agreeCols: IntArrayList,
    guide: Sample,
    stop: ExecutionControl,
): Boolean {
    for (i in 0 until agreeCols.size) {
        if (stop() || session.fixpointCancelled || session.probeCancelled) return false
        val col = agreeCols[i]
        val v = relaxation.colVarId[col]
        val ok = if (relaxation.colIsBool[col]) {
            when (val cur = session.boolValue(v)) {
                null -> session.probeBool(v, guide.bools[v])?.let { it !is PropagationResult.Unsat } ?: false
                else -> cur == guide.bools[v]
            }
        } else {
            val dom = session.intDomain(v)
            val target = guide.ints[v]
            when {
                !dom.contains(target) -> false
                dom.isFixed -> dom.min == target
                else -> session.probeInt(v, target)?.let { it !is PropagationResult.Unsat } ?: false
            }
        }
        if (!ok) return false
    }
    return true
}

private fun probeBoolWithFallback(session: PropagationSession, v: Int, pref: Boolean): Boolean {
    val first = session.probeBool(v, pref) ?: return false
    if (first !is PropagationResult.Unsat) return true
    return session.probeBool(v, !pref)?.let { it !is PropagationResult.Unsat } ?: false
}

private fun mostConfidentFractionalColumn(
    session: PropagationSession,
    relaxation: LpRelaxation,
    primal: DoubleArray,
    integralityTolerance: Double,
): Int {
    val limit = minOf(primal.size, relaxation.colVarId.size)
    var bestCol = -1
    var bestDist = Double.POSITIVE_INFINITY
    for (col in 0 until limit) {
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0) continue
        val fixed = if (relaxation.colIsBool[col]) {
            session.boolValue(v) != null
        } else {
            session.intDomain(v).isFixed
        }
        if (fixed) continue
        val x = primal[col]
        if (!x.isFinite()) continue
        val dist = abs(x - round(x))
        if (dist <= integralityTolerance) continue
        if (dist < bestDist) {
            bestDist = dist
            bestCol = col
        }
    }
    return bestCol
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
