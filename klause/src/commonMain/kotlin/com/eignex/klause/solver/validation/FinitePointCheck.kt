package com.eignex.klause.solver.validation

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PROPAGATION_CANCEL_FLOOR
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SelectedProjectionChecks
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.fitsLong

/*
 * Checks points that no engine enforced against one immutable [problem]: each point becomes the private root of a
 * disposable propagation state and the selected original-source relations are checked on the composed fixpoint.
 * A wipeout refutes the point; a fixpoint cut short by cancellation decides nothing.
 *
 * Propagators and occurrence indexes are built once per checker when every selected route is built in, since
 * built-in projections keep their mutable work in the state. A custom factory may open a private mechanism for
 * one live state, so those problems project afresh for each point.
 */
internal class FinitePointCheck(private val problem: Problem, private val enforcingPeers: Set<Int> = emptySet()) {
    private val finite = problem as? BakedProblem
    private val booleanRoot by lazy {
        finite?.takeIf {
            it.numIntVars == 0 && it.numRealVars == 0 && it.numFactors == 0 && !it.hasSymmetryBreaking &&
                it.factorProjections?.providers?.usesBuiltInRoleProviders != false
        }?.rootDeductions
    }
    private val shared: PropagationProblem? by lazy {
        // Without a prepared selection the projection uses built-in propagators only.
        if (finite?.factorProjections?.nativePropagation != false) PropagationProblem(problem) else null
    }
    private val checks: SelectedProjectionChecks? by lazy {
        finite?.factorProjections?.let {
            if (enforcingPeers.isEmpty()) it.originalChecks else SelectedProjectionChecks(it, enforcingPeers)
        }
    }

    private fun projection(): PropagationProblem = shared ?: PropagationProblem(problem)

    fun <V> check(
        candidate: Candidate<Sample, V>,
        cancellation: ExecutionControl,
        assumptions: Assumptions = Assumptions.None,
        onWork: (Long) -> Unit = {},
    ): Verification<Sample, V> = check(candidate, cancellation, assumptions, null, onWork)

    fun <V> check(
        candidate: Candidate<Sample, V>,
        cancellation: ExecutionControl,
        assumptions: Assumptions,
        onPropagationWork: ((() -> Long) -> Unit)?,
        onWork: (Long) -> Unit = {},
    ): Verification<Sample, V> {
        val sample = candidate.assignment
        if (sample.numBoolVars == problem.numBoolVars && sample.numIntVars == 0 && sample.numRealVars == 0) {
            booleanRoot?.let {
                return checkBooleanRoot(candidate, it, assumptions, cancellation, onPropagationWork, onWork)
            }
        }
        val unchecked = when {
            sample.numBoolVars < problem.numBoolVars || sample.numIntVars < problem.numIntVars ->
                Verification.Rejected("assignment does not cover the model's discrete variables")
            sample.exactInts?.any { !it.fitsLong() } == true ->
                Verification.Indeterminate("a finite checker cannot verify wide integer coordinates")
            // Unary pins and restrictions add nothing a point covering every discrete coordinate does not fix.
            else -> checkPointRestrictions(sample, assumptions, cancellation)
        }
        if (unchecked != null) {
            onWork(0L)
            return unchecked
        }
        val root = finite != null && problem.numRealVars == 0 &&
            sample.numBoolVars == problem.numBoolVars && sample.numIntVars == problem.numIntVars
        val point = if (root) {
            pointPins(sample, cancellation) ?: run {
                onWork(0L)
                return Verification.Indeterminate("point preparation cancelled")
            }
        } else null
        val session = if (point != null) {
            PropagationSession.forPointCheck(projection(), point, cancellation, onPropagationWork)
        } else {
            PropagationSession(projection(), cancellation,
                propagationCancelFloor = if (onPropagationWork == null) PROPAGATION_CANCEL_FLOOR else 0,
                onPropagationWork = onPropagationWork)
        }
        try {
            if (session.isUnsatAtRoot) return Verification.Rejected("root propagation refutes the assignment")
            if (session.fixpointCancelled || cancellation()) return Verification.Indeterminate("propagation cancelled")
            if (point == null) pinPoint(session, sample, cancellation)?.let { return it }
            // A cut fixpoint leaves the state under-propagated, so a surviving point proves nothing.
            if (session.fixpointCancelled || cancellation()) return Verification.Indeterminate("propagation cancelled")
            return when (session.checkSelectedProjection(checks, enforcingPeers)) {
                ComponentCheck.Feasible -> Verification.Accepted(candidate)
                is ComponentCheck.Infeasible -> Verification.Rejected("original source check refutes the assignment")
                ComponentCheck.Indeterminate, ComponentCheck.Paused ->
                    Verification.Indeterminate("original source check is unavailable or cancelled")
            }
        } finally {
            onWork(session.work)
        }
    }
}

private fun <V> checkBooleanRoot(
    candidate: Candidate<Sample, V>,
    root: PropagationResult,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    onPropagationWork: ((() -> Long) -> Unit)?,
    onWork: (Long) -> Unit,
): Verification<Sample, V> {
    val sample = candidate.assignment
    val cancelled = Verification.Indeterminate("point check cancelled")
    val refuted = Verification.Rejected("root deductions refute the assignment")
    var work = 0L
    onPropagationWork?.invoke { work }
    return try {
        checkPointRestrictions(sample, assumptions, cancellation) { work++ }?.let { return it }
        if (cancellation()) return cancelled
        work++
        when (root) {
            is PropagationResult.Unsat -> refuted
            is PropagationResult.Implied -> {
                val stride = PollStride(calls = FINITE_POINT_POLL_STRIDE)
                root.forEachBool { id, value ->
                    if (stride.due() && cancellation()) return cancelled
                    work++
                    if (sample.boolValue(id) != value) return refuted
                }
                if (cancellation()) cancelled else Verification.Accepted(candidate)
            }
        }
    } finally {
        onWork(work)
    }
}

internal fun checkPointRestrictions(
    sample: Sample,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    onCheck: () -> Unit = {},
): Verification<Nothing, Nothing>? {
    val refuted = Verification.Rejected("the assumptions refute the assignment")
    val cancelled = Verification.Indeterminate("restriction check cancelled")
    fun int(id: Int) = id in 0 until sample.numIntVars
    for (i in assumptions.boolKeys.indices) {
        if (cancellation()) return cancelled
        onCheck()
        val id = assumptions.boolKeys[i]
        if (id !in 0 until sample.numBoolVars || sample.boolValue(id) != assumptions.boolValues[i]) return refuted
    }
    for (i in assumptions.intKeys.indices) {
        if (cancellation()) return cancelled
        onCheck()
        val id = assumptions.intKeys[i]
        if (!int(id) || sample.intValue(id) != assumptions.intValues[i]) return refuted
    }
    val restrictions = assumptions.deductions
    restrictions.forEachIntMin { id, lower ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) < lower) return refuted
    }
    restrictions.forEachIntMax { id, upper ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) > upper) return refuted
    }
    restrictions.forEachIntHole { id, excluded ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) == excluded) return refuted
    }
    restrictions.forEachIntSet { id, survivors ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) !in survivors) return refuted
    }
    return null
}

private fun pointPins(sample: Sample, cancellation: ExecutionControl): Assumptions? {
    if (cancellation()) return null
    val stride = PollStride(calls = FINITE_POINT_POLL_STRIDE)
    val boolKeys = IntArray(sample.numBoolVars)
    val boolValues = BooleanArray(sample.numBoolVars)
    for (id in boolKeys.indices) {
        if (stride.due() && cancellation()) return null
        boolKeys[id] = id
        boolValues[id] = sample.boolValue(id)
    }
    val intKeys = IntArray(sample.numIntVars)
    val intValues = LongArray(sample.numIntVars)
    for (id in intKeys.indices) {
        if (stride.due() && cancellation()) return null
        intKeys[id] = id
        intValues[id] = sample.intValue(id)
    }
    return if (cancellation()) null else Assumptions(boolKeys, boolValues, intKeys, intValues)
}

private fun pinPoint(
    session: PropagationSession,
    sample: Sample,
    cancellation: ExecutionControl,
): Verification<Nothing, Nothing>? {
    for (id in 0 until session.problem.numBoolVars) {
        if (session.fixpointCancelled || cancellation()) return Verification.Indeterminate("propagation cancelled")
        if (session.pinBool(id, sample.boolValue(id)) is PropagationResult.Unsat) {
            return Verification.Rejected("bool $id = ${sample.boolValue(id)} conflicts")
        }
    }
    for (id in 0 until session.problem.numIntVars) {
        if (session.fixpointCancelled || cancellation()) return Verification.Indeterminate("propagation cancelled")
        if (session.pinInt(id, sample.intValue(id)) is PropagationResult.Unsat) {
            return Verification.Rejected("int $id = ${sample.intValue(id)} conflicts")
        }
    }
    return null
}
