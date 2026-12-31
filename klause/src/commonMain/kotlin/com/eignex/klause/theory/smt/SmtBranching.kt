package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.BooleanVariableBranching
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.DYNAMIC_BOOL_GROWTH_SLACK
import com.eignex.klause.solver.search.TRAIL_DENSE_BOOL_LIMIT
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.Vsids
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.PagedIntColumn
import kotlin.random.Random

// Permanent clauses and theory splits supply the remaining decisions. Keep the activity heap dense in
// the variables needed by model construction or implicated in conflicts, even for very wide words.
internal class SmtBranching : BooleanVariableBranching, BranchingState {
    private val activity = Vsids()
    private val variables = IntArrayList()

    // Match the trail's dense range, but leave pages of irrelevant gate variables unallocated.
    private val slots = PagedIntColumn(0, default = -1)
    private var slotCapacity = 0
    private val sparseSlots = MutableIntIntMap()
    private lateinit var trail: BranchingState
    private var drained = false

    fun beginQuery() {
        drained = false
    }

    fun requireLiteral(literal: Int) {
        index(literal ushr 1)
    }

    private fun slotOf(variable: Int): Int = when {
        variable in 0 until slotCapacity -> slots[variable]
        variable >= TRAIL_DENSE_BOOL_LIMIT -> sparseSlots.getOrDefault(variable, -1)
        else -> -1
    }

    private fun index(variable: Int): Int {
        val existing = slotOf(variable)
        if (existing >= 0) return existing
        val next = variables.size
        variables.add(variable)
        if (variable >= TRAIL_DENSE_BOOL_LIMIT) {
            sparseSlots.put(variable, next)
        } else {
            if (variable >= slotCapacity) {
                val grown = slotCapacity * 2 + DYNAMIC_BOOL_GROWTH_SLACK
                slotCapacity = maxOf(variable + 1, grown).coerceAtMost(TRAIL_DENSE_BOOL_LIMIT)
                slots.grow(slotCapacity)
            }
            slots[variable] = next
        }
        drained = false
        return next
    }

    override val numBoolVars: Int get() = variables.size
    override val numIntVars: Int get() = 0

    override fun needsBoolDecision(variable: Int): Boolean = trail.needsBoolDecision(variables[variable])

    override fun needsIntDecision(variable: Int): Boolean = false

    override fun fresh(): SmtBranching = SmtBranching()

    override fun pick(state: BranchingState, rng: Random): VarRef.Bool? {
        val variable = pickBool(state, rng)
        return if (variable >= 0) VarRef.Bool(variable) else null
    }

    override fun pickBool(state: BranchingState, rng: Random): Int {
        if (drained) return -1
        trail = state
        val slot = activity.pickBool(this, rng)
        if (slot < 0) {
            drained = true
            return -1
        }
        return variables[slot]
    }

    override fun onUnassign(variable: Int) {
        val slot = slotOf(variable)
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
