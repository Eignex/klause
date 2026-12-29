package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.resolveSearchClauses
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet

internal fun PropagationSession.projectSeedCore(
    assumptions: Assumptions,
    conflict: PropagationResult.Unsat,
    cancellation: ExecutionControl,
): PropagationResult.Unsat {
    val applied = conflict.conflictLevels.lastOrNull() ?: return conflict
    if (applied !in 2..assumptions.numBools || !assumptions.deductions.isEmpty || cancellation()) return conflict
    val failed = assumptions.boolKeys[applied - 1]
    val prior = boolValue(failed)
    val projection = AssumptionCoreProjection(this, assumptions, applied, cancellation)
    val seed = if (prior != null && prior != assumptions.boolValues[applied - 1]) {
        projection.reason(failed)
    } else {
        conflict.booleanConflictClause()
    } ?: return conflict
    val levels = projection.project(seed, failed) ?: return conflict
    return conflict.copy(conflictLevels = levels)
}

internal fun PropagationSession.projectTreeCore(
    assumptions: Assumptions,
    conflict: PropagationResult.Unsat?,
    cancellation: ExecutionControl,
): IntArray? {
    if (assumptions.numBools < 2 || assumptions.numInts != 0 || !assumptions.deductions.isEmpty ||
        !canProjectTreeConflict || cancellation()
    ) return null
    val clause = conflict?.booleanConflictClause() ?: return null
    return AssumptionCoreProjection(this, assumptions, assumptions.numBools, cancellation).project(clause)
}

internal fun PropagationResult.Unsat.booleanConflictClause(): IntArray? = learnedClause?.clause()?.literals

// The clause an analysis learned, alone or beside a stronger row.
internal fun ConflictAnalyzer.AnalysisResult.clause(): ConflictAnalyzer.AnalysisResult.Learned? = when (this) {
    is ConflictAnalyzer.AnalysisResult.Learned -> this
    is ConflictAnalyzer.AnalysisResult.LearnedPb -> fallbackClause
    is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> fallbackClause
    ConflictAnalyzer.AnalysisResult.NotApplicable -> null
}

private class AssumptionCoreProjection(
    private val session: PropagationSession,
    private val assumptions: Assumptions,
    private val applied: Int,
    private val cancellation: ExecutionControl,
) {
    private val state = session.explanationState
    private val roots = (session.problem as? BakedProblem)?.rootDeductions as? PropagationResult.Implied
    private val variables = session.numBoolVars
    private var remaining = CORE_PROJECTION_WORK_LIMIT

    private fun spend(visits: Int): Boolean {
        if (visits > remaining) return false
        remaining -= visits
        state.work += visits
        return !cancellation()
    }

    fun reason(variable: Int): IntArray? {
        val assigned = session.boolValue(variable) ?: return null
        val antecedents = state.booleanReasons.antecedentsAt(variable)
        if (antecedents == null) {
            val fid = state.booleanReasons.factorAt(variable)
            val nativeClause = if (fid >= 0) state.nativeClauseLiteralsForReason(fid) else null
            if (nativeClause != null) {
                if (nativeClause.size > CORE_PROJECTION_MAX_LITERALS || !spend(nativeClause.size)) return null
                return nativeClause
            }
            return if (state.booleanReasons.levelAt(variable) == 0 || roots?.boolValueOrNull(variable) == assigned) {
                intArrayOf(Lit.make(variable, assigned))
            } else null
        }
        // Lazy and integer reasons retain the certified prefix rather than materialize an unbounded proof.
        if (isLazyReason(antecedents) || antecedents.size >= CORE_PROJECTION_MAX_LITERALS ||
            !spend(antecedents.size + 1)
        ) return null
        return intArrayOf(Lit.make(variable, assigned)) + antecedents
    }
    fun project(clause: IntArray, failed: Int = -1): IntArray? {
        var resolvent = clause
        val resolved = IntHashSet()
        val needed = IntHashSet()
        repeat(CORE_PROJECTION_MAX_STEPS) {
            if (resolvent.isEmpty() || resolvent.size > CORE_PROJECTION_MAX_LITERALS || !spend(resolvent.size)) {
                return null
            }
            needed.clear()
            var pivot: Int? = null
            for (literal in resolvent) {
                val variable = Lit.variable(literal)
                if (variable !in 0 until variables) return null
                val index = assumptions.boolKeys.binarySearchInt(variable)
                val falsifiedByPin = index in 0 until applied &&
                    assumptions.boolValues[index] != Lit.isPositive(literal)
                // The final seed pin may be rejected or undone. It is still a premise of the seed proof.
                if (variable != failed && session.litTruth(literal) != false) return null
                if (falsifiedByPin) {
                    needed.add(index + 1)
                } else {
                    if (variable == failed) return null
                    pivot = literal
                    break
                }
            }
            if (pivot == null) {
                if (needed.isEmpty() || needed.size >= applied || !spend(needed.size)) return null
                return needed.toIntArray().also { it.sort() }
            }
            val literal = requireNotNull(pivot)
            val variable = Lit.variable(literal)
            if (!resolved.add(variable)) return null
            val antecedent = reason(variable) ?: return null
            if (!spend(resolvent.size + antecedent.size)) return null
            resolvent = resolveSearchClauses(resolvent, antecedent, literal) ?: return null
        }
        return null
    }
}
