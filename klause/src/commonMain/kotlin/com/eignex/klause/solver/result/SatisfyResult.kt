package com.eignex.klause.solver.result

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.Session
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.Solver
import com.eignex.klause.solver.SolverParams
import com.eignex.klause.solver.withSourceSemantics

/**
 * Result of [satisfyUnderAssumptions]: a satisfying model, a contradiction among the assumptions and the
 * hard constraints, an indeterminate stop, or a problem unsat independent of the assumptions.
 */
sealed interface SatisfyResult {
    /** Effective source interpretation, with assumption restrictions retained separately. */
    val semantics: EffectiveSourceSemantics?

    /** Satisfiable, carrying a model. */
    data class Sat(
        /** The satisfying assignment. */
        val sample: Sample,
        override val semantics: EffectiveSourceSemantics? = sample.semantics,
    ) : SatisfyResult

    /** Subset of the explicit and parameter assumptions jointly infeasible with the hard constraints.
     *  Sound but not necessarily minimal; the full input [Assumptions] when the backend extracts no sub-core. */
    data class UnsatUnderAssumptions(
        /** The assumption subset that caused infeasibility. */
        val core: Assumptions,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SatisfyResult

    /** Problem is unsat even with the assumptions dropped. */
    data class GloballyUnsat(
        /** The unsat core, when one is available. */
        val core: UnsatCore? = null,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SatisfyResult

    /** Indeterminate result (e.g. timeout). */
    data class Unknown(
        /** Why the result is indeterminate. */
        val reason: TerminationReason,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SatisfyResult
}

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
                val core = when {
                    !effective.deductions.isEmpty -> effective
                    minimizeCore && frozen.deductions.isEmpty -> {
                        val start = if (frozen.isEmpty) (engineCore ?: effective) else effective
                        val minimized = deletionMinimize(session, start, frozen, params)
                        if (engineCore != null && coreSize(engineCore) < coreSize(minimized)) engineCore else minimized
                    }
                    engineCore != null -> engineCore
                    else -> effective
                }
                SatisfyResult.UnsatUnderAssumptions(core)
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
): Assumptions {
    var current = assumptions
    val candidateBools = assumptions.boolKeys.copyOf()
    val candidateInts = assumptions.intKeys.copyOf()

    for (id in candidateBools) {
        if (frozen.isFrozenBool(id)) continue
        if (current.boolValueOrNull(id) == null) continue // already dropped
        val trial = current.dropBool(id)
        if (trial.isEmpty) continue
        if (solveWithTemporaryAssumptions(session, trial, params) is SolveResult.Unsat) {
            current = trial
        }
    }
    for (id in candidateInts) {
        if (frozen.isFrozenInt(id)) continue
        if (current.intValueOrNull(id) == null) continue
        val trial = current.dropInt(id)
        if (trial.isEmpty) continue
        if (solveWithTemporaryAssumptions(session, trial, params) is SolveResult.Unsat) {
            current = trial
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

// Seed order is bools first, one level each from 1 in `Assumptions.boolKeys` order, then ints from
// `numBools + 1`. Levels outside the seed range are dropped so the result stays a subset of the input.
internal fun projectSeedConflictToAssumptions(input: Assumptions, conflictLevels: IntArray): Assumptions {
    if (!input.deductions.isEmpty) return input
    val nb = input.boolKeys.size
    val ni = input.intKeys.size
    val boolHit = BooleanArray(nb)
    val intHit = BooleanArray(ni)
    for (lvl in conflictLevels) {
        val idx = lvl - 1
        if (idx in 0 until nb) {
            boolHit[idx] = true
        } else if (idx in nb until nb + ni) {
            intHit[idx - nb] = true
        }
    }
    var bc = 0
    for (h in boolHit) if (h) bc++
    var ic = 0
    for (h in intHit) if (h) ic++
    if (bc == 0 && ic == 0) {
        // No level maps to a seed assumption; the full input is still a sound core.
        return input
    }
    val bk = IntArray(bc)
    val bv = BooleanArray(bc)
    var w = 0
    for (i in 0 until nb) {
        if (boolHit[i]) {
            bk[w] = input.boolKeys[i]
            bv[w] = input.boolValues[i]
            w++
        }
    }
    val ik = IntArray(ic)
    val iv = LongArray(ic)
    w = 0
    for (i in 0 until ni) {
        if (intHit[i]) {
            ik[w] = input.intKeys[i]
            iv[w] = input.intValues[i]
            w++
        }
    }
    return Assumptions(bk, bv, ik, iv)
}
