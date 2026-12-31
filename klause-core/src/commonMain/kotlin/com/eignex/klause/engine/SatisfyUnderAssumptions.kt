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
    fun refutedWithoutPins(trial: Assumptions): Boolean {
        val result = solveWithTemporaryAssumptions(session, trial, params)
        if (result !is SolveResult.Unsat) return false
        current = trial
        if (trial.isEmpty) onUnconditionalUnsat(result)
        return trial.isEmpty
    }
    for (id in assumptions.boolKeys) {
        if (!frozen.isFrozenBool(id) && refutedWithoutPins(current.dropBool(id))) return current
    }
    for (id in assumptions.intKeys) {
        if (!frozen.isFrozenInt(id) && refutedWithoutPins(current.dropInt(id))) return current
    }
    return current
}

private fun Assumptions.dropBool(id: Int): Assumptions {
    val kept = boolKeys.indices.filter { boolKeys[it] != id }
    return Assumptions(
        boolKeys.sliceArray(kept), boolValues.sliceArray(kept), intKeys, intValues, deductions.withoutSetRestrictions(),
    )
}

private fun Assumptions.dropInt(id: Int): Assumptions {
    val kept = intKeys.indices.filter { intKeys[it] != id }
    return Assumptions(
        boolKeys, boolValues, intKeys.sliceArray(kept), intValues.sliceArray(kept), deductions.withoutSetRestrictions(),
    )
}
