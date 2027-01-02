package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.Bits
import kotlin.random.Random

/** Smallest value first (`indomain_min`). For bools: `false` then `true`. */
object IndomainMin : ValueSelector {
    override fun fresh() = this

    override fun values(session: PropagationSession, varRef: VarRef, rng: Random): Sequence<Long> = when (varRef) {
        is VarRef.Bool -> sequenceOf(0L, 1L)
        is VarRef.IntVar -> domainValuesAscending(session.intDomain(varRef.varId))
    }
}

// Like `IndomainMin`, except Boolean columns created by binary-column substitution try `true` first
// while unrelated Booleans and integers keep ascending order.
@InternalKlauseApi
class IndomainMinSubstitutedTrue(private val substitutedBools: Bits) : ValueSelector, SelectorConfigKeyed {
    override fun fresh() = this

    override fun configKey(): Any = this

    internal fun prefersTrue(varId: Int): Boolean = varId in 0 until substitutedBools.size && substitutedBools[varId]

    override fun values(session: PropagationSession, varRef: VarRef, rng: Random): Sequence<Long> = when (varRef) {
        is VarRef.Bool -> if (prefersTrue(varRef.varId)) sequenceOf(1L, 0L) else sequenceOf(0L, 1L)
        is VarRef.IntVar -> domainValuesAscending(session.intDomain(varRef.varId))
    }
}
