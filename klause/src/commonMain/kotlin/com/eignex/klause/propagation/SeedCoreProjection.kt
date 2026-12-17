package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.resolveSearchClauses
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.process.printErrorLine

internal fun PropagationSession.projectSeedCore(
    assumptions: Assumptions,
    conflict: PropagationResult.Unsat,
    cancellation: ExecutionControl,
): PropagationResult.Unsat {
    val applied = conflict.conflictLevels.lastOrNull() ?: return conflict
    val ineligible = when {
        applied !in 2..assumptions.numBools -> "non-boolean-prefix"
        !assumptions.deductions.isEmpty -> "deduced-restrictions"
        cancellation() -> "cancelled-before-projection"
        else -> null
    }
    if (ineligible != null) {
        if (applied > 128) printErrorLine("5421 seed-core decline: applied=$applied cause=$ineligible")
        return conflict
    }
    val failed = assumptions.boolKeys[applied - 1]
    val prior = boolValue(failed)
    val projection = AssumptionCoreProjection(this, assumptions, applied, cancellation)
    val rejectedPin = prior != null && prior != assumptions.boolValues[applied - 1]
    val seed = if (rejectedPin) {
        projection.reason(failed)
    } else {
        conflict.booleanConflictClause()
    }
    val levels = seed?.let { projection.project(it, failed) }
    if (levels != null) return conflict.copy(conflictLevels = levels)
    if (applied <= 128) return conflict
    printErrorLine("5421 seed-core decline: applied=$applied rejectedPin=$rejectedPin seedWidth=${seed?.size} " +
        "cause=${projection.decline ?: "no-boolean-conflict-clause"}")
    if (!rejectedPin || problem.numIntVars != 0 || problem.numRealVars != 0 || !canProjectTreeConflict) return conflict
    val audited = projection.traceRejectedPin(failed) ?: return conflict
    return conflict.copy(conflictLevels = audited)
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

private fun PropagationResult.Unsat.booleanConflictClause(): IntArray? = when (val learned = learnedClause) {
    is ConflictAnalyzer.AnalysisResult.Learned -> learned.literals
    is ConflictAnalyzer.AnalysisResult.LearnedPb -> learned.fallbackClause?.literals
    is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> learned.fallbackClause.literals
    else -> null
}

private class AssumptionCoreProjection(
    private val session: PropagationSession,
    private val assumptions: Assumptions,
    private val applied: Int,
    private val cancellation: ExecutionControl,
) {
    private val state = session.explanationState
    private val roots = (session.problem as? BakedProblem)?.rootDeductions as? PropagationResult.Implied
    private val variables = session.problem.numBoolVars
    private var remaining = 8_192
    var decline: String? = null
        private set

    private fun decline(cause: String): IntArray? {
        decline = cause
        return null
    }

    private fun spend(visits: Int): Boolean {
        if (visits > remaining) {
            decline = "visit-limit requested=$visits remaining=$remaining"
            return false
        }
        remaining -= visits
        state.work += visits
        if (cancellation()) {
            decline = "cancelled"
            return false
        }
        return true
    }

    fun reason(variable: Int): IntArray? {
        val assigned = session.boolValue(variable) ?: return decline("unassigned-reason")
        val antecedents = state.boolAntecedentsAt(variable)
        if (antecedents == null) {
            return if (roots?.boolValueOrNull(variable) == assigned) {
                intArrayOf(Lit.make(variable, assigned))
            } else decline("missing-reason")
        }
        // Lazy and integer reasons retain the certified prefix rather than materialize an unbounded proof.
        if (isLazyReason(antecedents)) return decline("lazy-reason")
        if (antecedents.size >= 128) return decline("reason-width width=${antecedents.size}")
        if (!spend(antecedents.size + 1)) return null
        return intArrayOf(Lit.make(variable, assigned)) + antecedents
    }
    fun project(clause: IntArray, failed: Int = -1): IntArray? {
        var resolvent = clause
        val resolved = IntHashSet()
        val needed = IntHashSet()
        repeat(128) {
            if (resolvent.isEmpty()) return decline("empty-resolvent")
            if (resolvent.size > 128) return decline("resolvent-width width=${resolvent.size}")
            if (!spend(resolvent.size)) return null
            needed.clear()
            var pivot: Int? = null
            for (literal in resolvent) {
                val variable = Lit.variable(literal)
                if (variable !in 0 until variables) return decline("non-boolean-literal")
                val index = assumptions.boolKeys.binarySearchInt(variable)
                val falsifiedByPin = index in 0 until applied &&
                    assumptions.boolValues[index] != Lit.isPositive(literal)
                // The final seed pin may be rejected or undone. It is still a premise of the seed proof.
                if (variable != failed && session.litTruth(literal) != false) return decline("nonfalse-literal")
                if (falsifiedByPin) {
                    needed.add(index + 1)
                } else {
                    if (variable == failed) return decline("failed-pin-not-a-premise")
                    pivot = literal
                    break
                }
            }
            if (pivot == null) {
                if (needed.isEmpty() || needed.size >= applied) return decline("no-reduction")
                if (!spend(needed.size)) return null
                return needed.toIntArray().also { it.sort() }
            }
            val literal = requireNotNull(pivot)
            val variable = Lit.variable(literal)
            if (!resolved.add(variable)) return decline("revisited-pivot")
            val antecedent = reason(variable) ?: return null
            if (!spend(resolvent.size + antecedent.size)) return null
            resolvent = resolveSearchClauses(resolvent, antecedent, literal) ?: return decline("invalid-resolution")
        }
        return decline("pivot-limit")
    }

    fun traceRejectedPin(failed: Int): IntArray? {
        val workLimit = 1_048_576
        var visits = 0
        var stopCause = ""
        fun charge(amount: Int): Boolean {
            if (amount > workLimit - visits) {
                stopCause = "visit-limit"
                return false
            }
            if (cancellation()) {
                stopCause = "cancelled"
                return false
            }
            visits += amount
            state.work += amount
            return true
        }
        fun stopped(cause: String): IntArray? {
            printErrorLine("5421 seed-core trace declined: cause=$cause visits=$visits")
            return null
        }
        val pending = IntArrayList()
        val seen = IntHashSet()
        val needed = IntHashSet()
        needed.add(applied)
        pending.add(Lit.make(failed, assumptions.boolValues[applied - 1]))
        while (pending.size > 0) {
            if (!charge(1)) return stopped(stopCause)
            val last = pending.size - 1
            val literal = pending[last]
            pending.removeAtSwap(last)
            val variable = Lit.variable(literal)
            if (variable !in 0 until variables || session.litTruth(literal) != false) {
                return stopped("nonfalse-boolean-literal")
            }
            if (!seen.add(variable)) continue
            val index = assumptions.boolKeys.binarySearchInt(variable)
            val assigned = !Lit.isPositive(literal)
            if (index in 0 until applied - 1 && assumptions.boolValues[index] == assigned) {
                needed.add(index + 1)
                continue
            }
            if (roots?.boolValueOrNull(variable) == assigned) continue
            val antecedents = state.boolAntecedentsAt(variable) ?: return stopped("missing-reason")
            if (isLazyReason(antecedents)) return stopped("lazy-reason")
            val position = state.boolPinPositionAt(variable)
            for (antecedent in antecedents) {
                if (!charge(1)) return stopped(stopCause)
                val premise = Lit.variable(antecedent)
                if (premise !in 0 until variables || state.boolPinPositionAt(premise) >= position) {
                    return stopped("noncausal-reason")
                }
                pending.add(antecedent)
            }
        }
        if (needed.size >= applied) return stopped("no-reduction")
        if (!charge(needed.size)) return stopped(stopCause)
        val levels = needed.toIntArray().also { it.sort() }
        if (cancellation()) return stopped("cancelled-after-sort")
        printErrorLine("5421 seed-core trace certified: applied=$applied premises=${levels.size} visits=$visits")
        return levels
    }
}
