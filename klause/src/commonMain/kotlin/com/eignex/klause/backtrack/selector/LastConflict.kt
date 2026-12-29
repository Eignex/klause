package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

/**
 * Last-conflict prioritisation (Lecoutre, Saïs, Tabary and Vidal, "Reasoning from last conflict(s) in
 * constraint programming", Artificial Intelligence 173, 2009, https://doi.org/10.1016/j.artint.2009.09.002).
 * Picks the variable of the most recent conflict while it is unpinned, otherwise delegates to [base]. The
 * priority clears when that variable commits or on restart.
 */
class LastConflict(internal val base: VariableSelector) :
    VariableSelector,
    IntConflictLiteralSelector {
    private val baseLiterals: IntConflictLiteralSelector? = base as? IntConflictLiteralSelector

    override val supportsIntConflictLiterals: Boolean
        get() = baseLiterals?.supportsIntConflictLiterals == true

    internal fun needsConflictFactors(): Boolean = base.needsConflictFactors()

    internal fun needsPropagationImplied(): Boolean = base.needsPropagationImplied()

    override fun fresh() = LastConflict(base.fresh())

    internal fun configKey(): Any = listOf("LastConflict", base.configKey())

    private var pending: VarRef? = null

    override fun onSessionCreated(session: PropagationSession) {
        base.onSessionCreated(session)
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val candidate = pending
        if (candidate != null) {
            if (session.isOpen(candidate)) return candidate
            pending = null
        }
        return base.pick(session, rng)
    }

    override fun pickBranch(
        session: PropagationSession,
        rng: Random,
        allowIntLiterals: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        val candidate = pending
        if (candidate != null) {
            if (session.isOpen(candidate)) {
                if (allowIntLiterals && candidate is VarRef.IntVar &&
                    baseLiterals?.pickOpenIntLiteralForVar(session, candidate.varId, out, openPredicate) == true
                ) {
                    return out
                }
                return out.setVariable(candidate)
            }
            pending = null
        }
        return baseLiterals?.pickBranch(session, rng, allowIntLiterals, out, openPredicate)
            ?: base.pick(session, rng)?.let(out::setVariable)
    }

    override fun pickOpenIntLiteralForVar(
        session: PropagationSession,
        varId: Int,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): Boolean = baseLiterals?.pickOpenIntLiteralForVar(session, varId, out, openPredicate) ?: false

    override fun onConflict(varRef: VarRef) {
        pending = varRef
        base.onConflict(varRef)
    }

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        if (varRef != null) pending = varRef
        base.onConflict(varRef, conflict)
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        pending = varRef
        base.onConflict(varRef, unsat)
    }

    override fun onConflictWithLiterals(
        varRef: VarRef?,
        conflict: BranchingConflict,
        unsat: PropagationResult.Unsat?,
        intLiterals: IntConflictLiteralBuffer?,
    ) {
        if (varRef != null) pending = varRef
        val litBase = baseLiterals
        when {
            litBase != null -> litBase.onConflictWithLiterals(varRef, conflict, unsat, intLiterals)
            varRef != null && unsat != null -> base.onConflict(varRef, unsat)
            else -> base.onConflict(varRef, conflict)
        }
    }

    override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
        baseLiterals?.onCommitIntLiteral(varId, isEq, threshold, preferFirst)
    }

    override fun onCommit(varRef: VarRef) {
        if (pending == varRef) pending = null
        base.onCommit(varRef)
    }

    override fun onPropagation(implied: PropagationResult.Implied) {
        base.onPropagation(implied)
    }

    override fun onRestart() {
        pending = null
        base.onRestart()
    }

    override fun onSolution(snapshot: Sample) {
        base.onSolution(snapshot)
    }

    override val tracksUnassign: Boolean get() = base.tracksUnassign
    override fun onUnassign(varRef: VarRef) = base.onUnassign(varRef)
}
