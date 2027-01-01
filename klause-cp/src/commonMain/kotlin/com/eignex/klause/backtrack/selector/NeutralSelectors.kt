package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.TieredVariableSelector
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.VariableBranching
import kotlin.random.Random
import com.eignex.klause.solver.search.Vsids as NeutralVsids

/** Bind a substrate-neutral branching to the finite lane; finite-only [VariableSelector] hooks are dropped. */
fun VariableBranching<BranchingState>.asSelector(): VariableSelector = NeutralVariableSelector(this)

/**
 * `Vsids` bound to the finite lane.
 *
 * @param decay Per-conflict multiplicative decay of every prior activity.
 * @param rescaleThreshold Increment at which every activity is scaled back down.
 */
@Suppress("FunctionNaming")
fun Vsids(decay: Double = 0.95, rescaleThreshold: Double = 1e100): VariableSelector =
    NeutralVsids(decay, rescaleThreshold).asSelector()

internal tailrec fun VariableSelector.literalVsids(): NeutralVsids? = when (this) {
    is LastConflict -> base.literalVsids()
    is TieredVariableSelector -> fallback.literalVsids()
    is NeutralVariableSelector -> vsids
    else -> null
}

private class NeutralVariableSelector(private val branching: VariableBranching<BranchingState>) :
    VariableSelector,
    SelectorConfigKeyed,
    SelectorNeeds,
    PrimitiveUnassignSelector {
    val vsids = branching as? NeutralVsids
    override fun configKey(): Any = vsids?.configKey() ?: branching

    override fun onSessionCreated(session: PropagationSession) {
        vsids?.ensureSized(session.branchingState)
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        branching.pick(session.branchingState, rng)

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
