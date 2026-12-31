package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.emptyIntArray

// Failure of an all-different filter: either a Hall violator subset whose domains' union holds fewer values
// than its size, or a bound tightening implied by a Hall interval that emptied one variable's domain.
@InternalKlauseApi
sealed interface AllDifferentConflict {
    @InternalKlauseApi
    class Hall(val vars: IntArray) : AllDifferentConflict

    @InternalKlauseApi
    class BoundsTighten(
        val vars: IntArray,
        val variable: Int,
        val lower: Boolean,
        val bound: Long,
    ) : AllDifferentConflict

    fun toReason(state: PropagationState, premises: IntArray = emptyIntArray()): IntArray? = when (this) {
        is Hall -> hallReason(state, vars, premises)
        is BoundsTighten -> boundsConflictReason(state, this, premises)
    }
}
