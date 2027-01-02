package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.PollStride
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

@InternalKlauseApi
sealed interface RootProbeSession : AutoCloseable {
    override fun close() {}

    class Ready internal constructor(
        val session: PropagationSession,
        val accounting: ExecutionControl,
        private val state: PropagationState,
        private val meter: RootWorkAccounting?,
    ) : RootProbeSession {
        fun rootDeductions(assumptions: Assumptions): PropagationResult.Implied =
            state.rootDeductions(assumptions, accounting)

        override fun close() {
            meter?.flush()
        }
    }

    class Refuted(val result: PropagationResult.Unsat) : RootProbeSession
    data object Cancelled : RootProbeSession
}

@InternalKlauseApi
fun Problem.openRootProbeSession(
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    collectConflictFactors: Boolean = false,
): RootProbeSession {
    if (cancellation()) return RootProbeSession.Cancelled
    val projection = PropagationProblem(this)
    if (cancellation()) return RootProbeSession.Cancelled
    val state = PropagationState(projection, assumptions, nativeSat = true)
    state.cancelFloor = 0
    state.trackExplanations = false
    state.collectConflictFactors = collectConflictFactors
    val accounting = if (cancellation.accounting != null) RootWorkAccounting(cancellation, state) else null
    val control = accounting ?: cancellation
    if (!state.seeded) {
        accounting?.flush()
        val unsat = state.bakedRootUnsat?.takeIf { state.conflictLevels == null }
            ?: state.unsatFrom(state.conflictLevels ?: emptyIntArray())
        return RootProbeSession.Refuted(unsat)
    }
    val conflict = state.runRootFixpoint(control, skipExpensiveBake = false)
    if (conflict != null) {
        accounting?.flush()
        return RootProbeSession.Refuted(state.unsatFrom(conflict))
    }
    if (state.runCancelled || control()) {
        accounting?.flush()
        return RootProbeSession.Cancelled
    }
    state.markRootFixpointPrepared()
    val session = PropagationSession.prepared(state, control, null).also { it.analyzeConflicts = false }
    return RootProbeSession.Ready(session, control, state, accounting)
}

// Opens one reusable level-0 PropagationSession for root probing and flushes work accounting on exit.
@InternalKlauseApi
inline fun <T> Problem.withRootProbeSession(
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    collectConflictFactors: Boolean = false,
    body: (RootProbeSession) -> T,
): T = openRootProbeSession(assumptions, cancellation, collectConflictFactors).use(body)

@InternalKlauseApi
fun Problem.freeBooleanProbeCandidates(
    maxCandidates: Int = Int.MAX_VALUE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    startVar: Int = 0,
    wrap: Boolean = true,
): IntArray {
    if (maxCandidates <= 0 || cancellation()) return intArrayOf()
    val live = BooleanArray(numBoolVars)
    val pinned = BooleanArray(numBoolVars)
    val poll = PollStride()
    fun stopped(): Boolean {
        cancellation.charge(10L)
        return poll.due() && cancellation()
    }
    for (factor in factors) {
        if (stopped()) return intArrayOf()
        for (variable in factor.boolVars) {
            if (stopped()) return intArrayOf()
            live[variable] = true
        }
        if (factor is Clause && factor.literals.size == 1 && factor.allLiteralsBool(numBoolVars)) {
            pinned[Lit.variable(factor.literals[0])] = true
        }
    }
    var hasCandidate = false
    for (variable in live.indices) {
        if (stopped()) return intArrayOf()
        if (live[variable] && !pinned[variable]) hasCandidate = true
    }
    if (!hasCandidate || cancellation()) return intArrayOf()
    val root = if (this is BakedProblem) rootDeductions else propagate(cancellation = cancellation)
    if (root !is PropagationResult.Implied || cancellation()) return intArrayOf()
    val start = startVar.coerceIn(0, numBoolVars)
    val candidates = IntArrayList()
    fun collect(variables: IntRange) {
        for (variable in variables) {
            if (stopped()) return
            if (!live[variable] || pinned[variable] || root.boolValueOrNull(variable) != null) continue
            candidates.add(variable)
            if (candidates.size == maxCandidates) return
        }
    }
    collect(start until numBoolVars)
    if (wrap && start > 0 && candidates.size < maxCandidates && !cancellation()) collect(0 until start)
    return candidates.toIntArray()
}

// Probing sweep over [candidates] using one persistent PropagationSession instead of rebuilding state per literal.
// A consumer that proved a failed positive literal can keep its implication without spending the second probe.
// Returns the index of the first uncompleted candidate, or `candidates.size` when all finished.
@InternalKlauseApi
inline fun Problem.sweepBooleanProbes(
    candidates: IntArray,
    cancellation: ExecutionControl,
    afterPositive: (Int, PropagationResult) -> Boolean,
    afterNegative: (Int, PropagationResult, PropagationResult) -> Unit,
): Int {
    if (candidates.isEmpty()) return 0
    return withRootProbeSession(Assumptions.None, cancellation) { opened ->
        when (opened) {
            RootProbeSession.Cancelled -> 0
            is RootProbeSession.Refuted -> {
                if (afterPositive(candidates[0], opened.result)) candidates.size else candidates.size
            }
            is RootProbeSession.Ready -> {
                val session = opened.session
                val control = opened.accounting
                for (idx in candidates.indices) {
                    if (control()) return@withRootProbeSession idx
                    val variable = candidates[idx]
                    val positive = session.probeBoolImplied(variable, true) ?: return@withRootProbeSession idx
                    if (positive !is PropagationResult.Unsat) session.popLast()
                    if (!afterPositive(variable, positive)) continue
                    if (control()) return@withRootProbeSession idx
                    val negative = session.probeBoolImplied(variable, false) ?: return@withRootProbeSession idx
                    if (negative !is PropagationResult.Unsat) session.popLast()
                    afterNegative(variable, positive, negative)
                    if (control()) return@withRootProbeSession idx + 1
                }
                candidates.size
            }
        }
    }
}
