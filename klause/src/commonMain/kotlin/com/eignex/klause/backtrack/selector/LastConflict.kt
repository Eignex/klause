package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

/**
 * Last-conflict prioritisation (Lecoutre, Saïs, Tabary and Vidal, "Reasoning from last conflict(s) in
 * constraint programming", Artificial Intelligence 173, 2009, https://doi.org/10.1016/j.artint.2009.09.002).
 * Picks the variable of the most recent conflict while it is unpinned, otherwise delegates to [base]. The
 * priority clears when that variable commits or on restart.
 */
class LastConflict(private val base: VariableSelector) : VariableSelector {
    private val primitiveUnassign = base.primitiveUnassignOrNull()

    internal fun needsConflictFactors(): Boolean = base.needsConflictFactors()

    internal fun needsPropagationImplied(): Boolean = base.needsPropagationImplied()

    override fun fresh() = LastConflict(base.fresh())

    internal fun configKey(): Any = listOf("LastConflict", base.configKey())

    private var pending: VarRef? = null

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val candidate = pending
        if (candidate != null) {
            val stillFree = when (candidate) {
                is VarRef.Bool -> session.needsBoolDecision(candidate.varId)
                is VarRef.IntVar -> session.needsIntDecision(candidate.varId)
            }
            if (stillFree) return candidate
            pending = null
        }
        return base.pick(session, rng)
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
    internal fun onUnassignBool(varId: Int) {
        val primitive = primitiveUnassign
        if (primitive != null) primitive.onUnassignBool(varId) else base.onUnassign(VarRef.Bool(varId))
    }
    internal fun onUnassignInt(varId: Int) {
        val primitive = primitiveUnassign
        if (primitive != null) primitive.onUnassignInt(varId) else base.onUnassign(VarRef.IntVar(varId))
    }
}
