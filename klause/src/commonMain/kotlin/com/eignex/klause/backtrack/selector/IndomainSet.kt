package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

internal class IndomainSet(private val allowedValues: LongArray) :
    ValueSelector,
    SelectorConfigKeyed {

    override fun fresh() = this

    override fun configKey(): Any = listOf("IndomainSet", allowedValues.toList())
    override fun values(session: PropagationSession, varRef: VarRef, rng: Random): Sequence<Long> = when (varRef) {
        is VarRef.Bool -> allowedValues.asSequence().filter { it == 0L || it == 1L }

        is VarRef.IntVar -> {
            val d = session.intDomain(varRef.varId)
            allowedValues.asSequence().filter { it in d }
        }
    }
}
