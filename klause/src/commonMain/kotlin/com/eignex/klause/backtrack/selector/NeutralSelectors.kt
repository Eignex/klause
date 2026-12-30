package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.VariableBranching
import kotlin.random.Random
import com.eignex.klause.solver.search.Vsids as NeutralVsids

/** Bind a substrate-neutral branching to the finite lane; finite-only [VariableSelector] hooks are dropped. */
fun VariableBranching<BranchingState>.asSelector(): VariableSelector = NeutralVariableSelector(this)

/**
 * [com.eignex.klause.solver.search.Vsids] bound to the finite lane.
 *
 * @param decay Per-conflict multiplicative decay of every prior activity.
 * @param rescaleThreshold Increment at which every activity is scaled back down.
 */
@Suppress("FunctionNaming")
fun Vsids(decay: Double = 0.95, rescaleThreshold: Double = 1e100): VariableSelector =
    NeutralVsids(decay, rescaleThreshold).asSelector()

private class NeutralVariableSelector(private val branching: VariableBranching<BranchingState>) :
    VariableSelector,
    SelectorConfigKeyed,
    SelectorNeeds,
    PrimitiveUnassignSelector,
    IntConflictLiteralSelector {
    private val vsids = branching as? NeutralVsids
    override val supportsIntConflictLiterals: Boolean get() = vsids != null
    override fun configKey(): Any = (branching as? NeutralVsids)?.configKey() ?: branching

    override fun onSessionCreated(session: PropagationSession) {
        vsids?.ensureSized(session.branchingState)
    }

    override fun onSessionAttached(session: PropagationSession) {
        vsids?.ensureSized(session.branchingState)
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        branching.pick(session.branchingState, rng)

    override fun pickBranch(
        session: PropagationSession,
        rng: Random,
        allowIntLiterals: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        val v = vsids
        return if (allowIntLiterals && v != null) {
            v.pickWithIntLiteral(session.branchingState, rng, out, openPredicate)
        } else {
            branching.pick(session.branchingState, rng)?.let(out::setVariable)
        }
    }

    override fun pickOpenIntLiteralForVar(
        session: PropagationSession,
        varId: Int,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): Boolean = vsids?.pickBestOpenIntLiteralForVar(session.branchingState, varId, out, openPredicate) ?: false

    override fun fresh(): VariableSelector = NeutralVariableSelector(branching.fresh())

    override fun onConflict(varRef: VarRef) {
        branching.onConflict(varRef)
    }

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        branching.onConflict(varRef, conflict)
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        branching.onConflict(varRef, BranchingConflict(unsat.conflictBools, unsat.conflictInts))
    }

    override fun onConflictWithLiterals(
        varRef: VarRef?,
        conflict: BranchingConflict,
        unsat: PropagationResult.Unsat?,
        intLiterals: IntConflictLiteralBuffer?,
    ) {
        val v = vsids
        if (v != null) {
            v.onConflictWithIntLiterals(varRef, conflict, intLiterals)
        } else {
            branching.onConflict(varRef, conflict)
        }
    }

    override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
        vsids?.onCommitIntLiteral(varId, isEq, threshold, preferFirst)
    }

    override fun onCommit(varRef: VarRef) {
        branching.onCommit(varRef)
    }

    override fun onRestart() {
        branching.onRestart()
    }

    override val tracksUnassign: Boolean get() = branching.tracksUnassign

    override fun onUnassign(varRef: VarRef) {
        branching.onUnassign(varRef)
    }

    override fun onUnassignBool(varId: Int) {
        val v = vsids
        if (v != null) v.onUnassignBool(varId) else branching.onUnassign(VarRef.Bool(varId))
    }

    override fun onUnassignInt(varId: Int) {
        val v = vsids
        if (v != null) v.onUnassignInt(varId) else branching.onUnassign(VarRef.IntVar(varId))
    }
}
