package com.eignex.klause.lp.primal

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs
import kotlin.math.round

@InternalKlauseApi
fun snapshotDiscreteAssignment(
    session: PropagationSession,
    problem: Problem = session.problem,
): Sample = Sample.fromOwned(
    BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: false },
    LongArray(problem.numIntVars) { session.intDomain(it).min },
)

@InternalKlauseApi
fun pinnedDiscreteLeaf(session: PropagationSession): Sample? =
    if (session.checkSelectedProjection() == ComponentCheck.Feasible) snapshotDiscreteAssignment(session) else null

// Pins most-confident discrete variables first with two-sided fallback through `probeInt`/`probeBool`, so a
// non-null result is a discrete search leaf. Continuous completion remains the caller's duty.
@InternalKlauseApi
fun pinTowardLp(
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

private fun <T> LpPrimalScope<T>.diveBelow(cutoff: Double, step: LpDiveStep, guide: Sample?, maxSteps: Int): T? {
    val restricted = step.resultBelow(cutoff, objectiveConstant, objectiveClosureTolerance) ?: return null
    return runLpDiving(restricted.primal, guide, maxSteps)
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
