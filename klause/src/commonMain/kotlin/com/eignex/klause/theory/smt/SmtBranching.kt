package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.VariableBranching
import com.eignex.klause.solver.search.Vsids
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import kotlin.random.Random

// Permanent clauses and theory splits supply the remaining decisions. Keep the activity heap dense in
// the variables needed by model construction or implicated in conflicts, even for very wide words.
internal class SmtBranching : VariableBranching<BranchingState>, BranchingState {
    private val activity = Vsids()
    private val variables = IntArrayList()
    private val indices = MutableIntIntMap()
    private lateinit var trail: BranchingState
    private var drained = false

    fun beginQuery() {
        drained = false
    }

    fun requireLiteral(literal: Int) {
        index(literal ushr 1)
    }

    private fun index(variable: Int): Int {
        val existing = indices.getOrDefault(variable, -1)
        if (existing >= 0) return existing
        val next = variables.size
        variables.add(variable)
        indices.put(variable, next)
        drained = false
        return next
    }

    override val numBoolVars: Int get() = variables.size
    override val numIntVars: Int get() = 0

    override fun needsBoolDecision(variable: Int): Boolean = trail.needsBoolDecision(variables[variable])

    override fun needsIntDecision(variable: Int): Boolean = false

    override fun fresh(): SmtBranching = SmtBranching()

    override fun pick(state: BranchingState, rng: Random): VarRef.Bool? {
        if (drained) return null
        trail = state
        val picked = activity.pick(this, rng) as VarRef.Bool?
        drained = picked == null
        return picked?.let { VarRef.Bool(variables[it.varId]) }
    }

    override val tracksUnassign: Boolean get() = true

    override fun onUnassign(varRef: VarRef) {
        val slot = indices.getOrDefault(varRef.varId, -1)
        if (slot < 0) return
        drained = false
        activity.onUnassignBool(slot)
    }

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        val failed = (varRef as? VarRef.Bool)?.let { VarRef.Bool(index(it.varId)) }
        val slots = IntArray(conflict.bools.size) { index(conflict.bools[it]) }
        activity.ensureSized(this)
        activity.onConflict(failed, BranchingConflict(slots))
    }
}
