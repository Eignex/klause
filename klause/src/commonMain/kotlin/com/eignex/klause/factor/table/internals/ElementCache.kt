package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

// Only cells selectable under this index domain can wake the element. Aliases share one entry.
internal class ElementCache(val indexDomain: IntDomain) {
    var resultDomain: IntDomain? = null
    val cellDomains = MutableIntObjectMap<IntDomain>()
    val excludeBuf = IntArrayList()

    fun hasChangedCell(state: PropagationState, factorId: Int): Boolean =
        state.anyIntEventDirtyVar(factorId) { vid ->
            state.checkFiniteWork()
            val domain = cellDomains[vid]
            domain != null && domain !== state.intDomains[vid]
        }
}
