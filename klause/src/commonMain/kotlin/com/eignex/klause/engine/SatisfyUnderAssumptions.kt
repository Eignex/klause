package com.eignex.klause.engine

import com.eignex.klause.result.SatisfyResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions

/**
 * Run `solver` with [assumptions] pinned for this call and return a [SatisfyResult].
 *
 * Parameter assumptions merge with [assumptions], with explicit pins taking precedence. On `Unsat`,
 * the merged assumption subset returned in [SatisfyResult.UnsatUnderAssumptions.core]
 * is sound (jointly infeasible with the hard constraints) but not guaranteed minimal unless
 * [minimizeCore] is set. Minimization runs inside a single [Session] so retained learned clauses,
 * branching activities, and LP basis state survive across deletion trials.
 */
fun <P : SolverParams> Solver<P>.satisfyUnderAssumptions(
    assumptions: Assumptions,
    params: P,
    minimizeCore: Boolean = false,
): SatisfyResult = session().use { it.satisfyUnderAssumptions(assumptions, params, minimizeCore) }

internal fun <P : SolverParams> satisfyUnderAssumptionsInSession(
    session: Session<P>,
    assumptions: Assumptions,
    params: P,
    minimizeCore: Boolean,
    pushedScope: Assumptions = Assumptions.None,
    isRootUnsat: () -> Boolean = { false },
): SatisfyResult {
    val frozen = params.assumptions.mergedWith(pushedScope)
    val effective = frozen.mergedWith(assumptions)
    val result = solveWithTemporaryAssumptions(session, assumptions, params)
    return when (result) {
        is SolveResult.Sat -> SatisfyResult.Sat(result.assignment)

        is SolveResult.Unsat ->
            if ((effective.isEmpty && effective.deductions.isEmpty) || isRootUnsat()) {
                SatisfyResult.GloballyUnsat(result.core)
            } else {
                val engineCore = result.assumptionCore?.takeIf { !it.isEmpty && effective.deductions.isEmpty }
                var unconditionalCore = result.core
                val core = when {
                    !effective.deductions.isEmpty -> effective
                    minimizeCore && frozen.deductions.isEmpty -> {
                        val start = if (frozen.isEmpty) (engineCore ?: effective) else effective
                        val minimized = deletionMinimize(session, start, frozen, params) { unsat ->
                            if (unsat.core != null) unconditionalCore = unsat.core
                        }
                        if (engineCore != null && coreSize(engineCore) < coreSize(minimized)) engineCore else minimized
                    }
                    engineCore != null -> engineCore
                    else -> effective
                }
                if (core.isEmpty && core.deductions.isEmpty) {
                    SatisfyResult.GloballyUnsat(unconditionalCore)
                } else {
                    SatisfyResult.UnsatUnderAssumptions(core)
                }
            }

        is SolveResult.Unknown -> SatisfyResult.Unknown(result.reason)
    }.withSourceSemantics(session.problem.semantics)
}

private fun <P : SolverParams> solveWithTemporaryAssumptions(
    session: Session<P>,
    assumptions: Assumptions,
    params: P,
): SolveResult {
    if (assumptions.isEmpty && assumptions.deductions.isEmpty) return session.solve(params)
    session.push(assumptions)
    return try {
        session.solve(params)
    } finally {
        session.pop()
    }
}

private fun coreSize(assumptions: Assumptions): Int = assumptions.numBools + assumptions.numInts

// Deletion-based MUS minimization at one solve per pin: a pin whose removal keeps the problem unsat is
// dropped. Frozen parameter and outer-session pins stay. Callers skip it under inherited deductions,
// since deleting a pin can restore a shadowed restriction.
private fun <P : SolverParams> deletionMinimize(
    session: Session<P>,
    assumptions: Assumptions,
    frozen: Assumptions,
    params: P,
    onUnconditionalUnsat: (SolveResult.Unsat) -> Unit,
): Assumptions {
    var current = assumptions
    val candidateBools = assumptions.boolKeys.copyOf()
    val candidateInts = assumptions.intKeys.copyOf()

    for (id in candidateBools) {
        if (frozen.isFrozenBool(id)) continue
        if (current.boolValueOrNull(id) == null) continue // already dropped
        val trial = current.dropBool(id)
        val trialResult = solveWithTemporaryAssumptions(session, trial, params)
        if (trialResult is SolveResult.Unsat) {
            current = trial
            if (trial.isEmpty) {
                onUnconditionalUnsat(trialResult)
                return current
            }
        }
    }
    for (id in candidateInts) {
        if (frozen.isFrozenInt(id)) continue
        if (current.intValueOrNull(id) == null) continue
        val trial = current.dropInt(id)
        val trialResult = solveWithTemporaryAssumptions(session, trial, params)
        if (trialResult is SolveResult.Unsat) {
            current = trial
            if (trial.isEmpty) {
                onUnconditionalUnsat(trialResult)
                return current
            }
        }
    }
    return current
}

private fun Assumptions.dropBool(id: Int): Assumptions {
    val idx = boolKeys.toList().indexOf(id)
    if (idx < 0) return this
    val nk = IntArray(boolKeys.size - 1)
    val nv = BooleanArray(boolKeys.size - 1)
    boolKeys.copyInto(nk, 0, 0, idx)
    boolValues.copyInto(nv, 0, 0, idx)
    boolKeys.copyInto(nk, idx, idx + 1)
    boolValues.copyInto(nv, idx, idx + 1)
    return Assumptions(nk, nv, intKeys, intValues, deductions.withoutSetRestrictions())
}

private fun Assumptions.dropInt(id: Int): Assumptions {
    val idx = intKeys.toList().indexOf(id)
    if (idx < 0) return this
    val nk = IntArray(intKeys.size - 1)
    val nv = LongArray(intKeys.size - 1)
    intKeys.copyInto(nk, 0, 0, idx)
    intValues.copyInto(nv, 0, 0, idx)
    intKeys.copyInto(nk, idx, idx + 1)
    intValues.copyInto(nv, idx, idx + 1)
    return Assumptions(boolKeys, boolValues, nk, nv, deductions.withoutSetRestrictions())
}
