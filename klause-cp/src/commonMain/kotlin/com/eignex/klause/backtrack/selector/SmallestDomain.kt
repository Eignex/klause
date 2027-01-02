package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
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
import com.eignex.util.collections.Bits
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

// First-fail extended for presolved models: branches on binary literals of undecided `ComparisonClause`
// factors and defers expansion-added equality indicators (`b <-> (x == v)`) while their integer `x` is open.
@InternalKlauseApi
class FirstFailComparisonClauses(
    private val deferredBools: Bits? = null,
) : VariableSelector, IntConflictLiteralSelector, SelectorNeeds, SelectorConfigKeyed {
    private var clauses: Array<ComparisonClause> = emptyArray()
    private var clauseMinVar: IntArray = emptyIntArray()
    private var deferredOwnerInt: IntArray? = null

    override fun fresh(): VariableSelector = FirstFailComparisonClauses(deferredBools)
    override fun configKey(): Any = FirstFailComparisonClauses::class to deferredBools
    override val supportsIntConflictLiterals: Boolean get() = clauses.isNotEmpty()

    override fun onSessionCreated(session: PropagationSession) {
        val found = session.problem.factors.filterIsInstance<ComparisonClause>()
        if (found.isEmpty()) {
            clauses = emptyArray()
            clauseMinVar = emptyIntArray()
        } else {
            clauses = found.sortedBy { it.vars.min() }.toTypedArray()
            clauseMinVar = IntArray(clauses.size) { clauses[it].vars.min() }
        }
        deferredOwnerInt = deferredBools?.let { buildDeferredOwners(session, it) }
    }

    override fun onSessionAttached(session: PropagationSession) = Unit

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val owners = deferredOwnerInt ?: return SmallestDomain.pick(session, rng)
        var bestBool = -1
        var deferredBool = -1
        var bestInt = -1
        var bestIntCount = Long.MAX_VALUE
        session.forEachOpenVariable(
            onBool = { b ->
                val owner = if (b < owners.size) owners[b] else -1
                if (owner >= 0 && !session.intDomain(owner).isFixed) {
                    if (deferredBool < 0) deferredBool = b
                } else if (bestBool < 0) {
                    bestBool = b
                }
            },
            onInt = { v ->
                if (bestBool < 0) {
                    val count = session.intDomain(v).valueCount
                    if (bestInt < 0 || count < bestIntCount) {
                        bestInt = v
                        bestIntCount = count
                    }
                }
            },
        )
        return when {
            bestBool >= 0 -> VarRef.Bool(bestBool)
            bestInt >= 0 -> VarRef.IntVar(bestInt)
            deferredBool >= 0 -> VarRef.Bool(deferredBool)
            else -> null
        }
    }

    override fun pickBranch(
        session: PropagationSession,
        rng: Random,
        allowIntLiterals: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        val bestVar = pick(session, rng) ?: return null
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

private fun buildDeferredOwners(session: PropagationSession, deferredBools: Bits): IntArray? {
    val numBools = minOf(session.numBoolVars, deferredBools.size)
    if (numBools <= 0) return null
    val owners = IntArray(numBools) { -1 }
    val constrained = Bits(numBools)
    for (factor in session.problem.factors) {
        when (factor) {
            is Linear -> if (factor.isReifiedIntegerRow && factor.vars.size == 1 && factor.op == LinearOp.EQ) {
                val b = factor.activatorBoolVar
                if (b in 0 until numBools && deferredBools[b]) owners[b] = factor.vars[0]
            }
            is PseudoBoolean, is Cardinality, is Clause -> {
                for (b in factor.boolVars) if (b in 0 until numBools && deferredBools[b]) constrained.set(b)
            }
            else -> Unit
        }
    }
    var any = false
    for (b in 0 until numBools) {
        if (owners[b] >= 0 && constrained[b]) any = true else owners[b] = -1
    }
    return if (any) owners else null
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
