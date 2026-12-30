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
class LastConflict(internal val base: VariableSelector) : VariableSelector {
    private var pending: VarRef? = null

    internal val intLiterals: IntConflictLiteralSelector = object : WrappedIntLiterals(base) {
        override fun pickBranch(
            session: PropagationSession,
            rng: Random,
            allowIntLiterals: Boolean,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): IntBranchChoice? {
            val candidate = openPending(session)
                ?: return super.pickBranch(session, rng, allowIntLiterals, out, openPredicate)
            if (allowIntLiterals && candidate is VarRef.IntVar &&
                pickOpenIntLiteralForVar(session, candidate.varId, out, openPredicate)
            ) {
                return out
            }
            return out.setVariable(candidate)
        }

        override fun onConflictWithLiterals(
            varRef: VarRef?,
            conflict: BranchingConflict,
            unsat: PropagationResult.Unsat?,
            intLiterals: IntConflictLiteralBuffer?,
        ) {
            if (varRef != null) pending = varRef
            super.onConflictWithLiterals(varRef, conflict, unsat, intLiterals)
        }
    }

    internal fun needsConflictFactors(): Boolean = base.needsConflictFactors()

    internal fun needsPropagationImplied(): Boolean = base.needsPropagationImplied()

    override fun fresh() = LastConflict(base.fresh())

    internal fun configKey(): Any = listOf("LastConflict", base.configKey())

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        openPending(session) ?: base.pick(session, rng)

    private fun openPending(session: PropagationSession): VarRef? {
        pending?.let { if (!session.isOpen(it)) pending = null }
        return pending
    }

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
