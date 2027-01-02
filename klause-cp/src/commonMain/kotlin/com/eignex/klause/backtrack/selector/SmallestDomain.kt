package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.arrays.emptyIntArray
import kotlin.random.Random

/**
 * First-fail: smallest current domain wins. Unpinned bools count as size 2. Ties broken by variable id,
 * bools before ints.
 */
object SmallestDomain : VariableSelector {
    override fun fresh() = this

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        session.highestOpenVariable(boolScore = { 2L.inv() }) { session.intDomain(it).valueCount.inv() }
}

// First-fail extended with binary comparison choices from undecided `ComparisonClause` factors, so folding
// reified comparison indicators keeps those size-2 decisions available to first-fail search.
@InternalKlauseApi
class FirstFailComparisonClauses : VariableSelector, IntConflictLiteralSelector, SelectorNeeds, SelectorConfigKeyed {
    private var clauses: Array<ComparisonClause> = emptyArray()
    private var clauseMinVar: IntArray = emptyIntArray()

    override fun fresh(): VariableSelector = FirstFailComparisonClauses()
    override fun configKey(): Any = FirstFailComparisonClauses::class
    override val supportsIntConflictLiterals: Boolean get() = clauses.isNotEmpty()

    override fun onSessionAttached(session: PropagationSession) {
        val found = session.problem.factors.filterIsInstance<ComparisonClause>()
        if (found.isEmpty()) {
            clauses = emptyArray()
            clauseMinVar = emptyIntArray()
            return
        }
        clauses = found.sortedBy { it.vars.min() }.toTypedArray()
        clauseMinVar = IntArray(clauses.size) { clauses[it].vars.min() }
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? = SmallestDomain.pick(session, rng)

    override fun pickBranch(
        session: PropagationSession,
        rng: Random,
        allowIntLiterals: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        val bestVar = SmallestDomain.pick(session, rng) ?: return null
        if (!allowIntLiterals || clauses.isEmpty() || bestVar is VarRef.Bool) return out.setVariable(bestVar)
        val bestIsBinary = session.intDomain(bestVar.varId).valueCount == 2L
        return pickComparisonLiteral(session, bestVar.varId, bestIsBinary, out, openPredicate)
            ?: out.setVariable(bestVar)
    }

    private fun pickComparisonLiteral(
        session: PropagationSession,
        bestVarId: Int,
        bestIsBinary: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        var bestLitVar = if (bestIsBinary) bestVarId else Int.MAX_VALUE
        var bestIsEq = false
        var bestThreshold = Long.MAX_VALUE
        var found = false
        for (i in clauses.indices) {
            if (clauseMinVar[i] > bestLitVar || (!found && bestIsBinary && clauseMinVar[i] >= bestLitVar)) break
            val clause = clauses[i]
            if (!isComparisonClauseEntailed(session, clause)) {
                for (k in clause.vars.indices) {
                    val v = clause.vars[k]
                    val eligibleVar = v < bestLitVar || (v == bestLitVar && (found || !bestIsBinary))
                    val op = clause.ops[k]
                    val isEq = op == LinearOp.EQ || op == LinearOp.NE
                    val threshold = if (eligibleVar) {
                        openLiteralThreshold(session.intDomain(v), op, clause.consts[k])
                    } else null
                    val better = threshold != null && openPredicate.isOpen(v, isEq, threshold) &&
                        (!found || v < bestLitVar || threshold < bestThreshold ||
                            (threshold == bestThreshold && isEq && !bestIsEq))
                    if (better) {
                        bestLitVar = v
                        bestIsEq = isEq
                        bestThreshold = threshold
                        found = true
                    }
                }
            }
        }
        return if (found) out.setIntLiteral(bestLitVar, bestIsEq, bestThreshold, preferFirst = true) else null
    }

    override fun pickOpenIntLiteralForVar(
        session: PropagationSession,
        varId: Int,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): Boolean = false

    override fun onConflictWithLiterals(
        varRef: VarRef?,
        conflict: BranchingConflict,
        unsat: PropagationResult.Unsat?,
        intLiterals: IntConflictLiteralBuffer?,
    ) = Unit

    override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) = Unit
}

private fun isComparisonClauseEntailed(session: PropagationSession, clause: ComparisonClause): Boolean {
    for (k in clause.vars.indices) {
        val d = session.intDomain(clause.vars[k])
        val c = clause.consts[k]
        val entailed = when (clause.ops[k]) {
            LinearOp.LE -> d.max <= c
            LinearOp.GE -> d.min >= c
            LinearOp.EQ -> d.isFixed && d.min == c
            LinearOp.NE -> c !in d
        }
        if (entailed) return true
    }
    return false
}

private fun openLiteralThreshold(domain: IntDomain, op: LinearOp, c: Long): Long? = when (op) {
    LinearOp.LE -> if (domain.min <= c && c < domain.max) c else null
    LinearOp.GE -> if (domain.min < c && c <= domain.max) c - 1L else null
    LinearOp.EQ, LinearOp.NE -> if (c in domain) c else null
}
