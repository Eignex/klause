package com.eignex.klause.propagation.factor.global

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.bigIntOf

internal fun AllDifferent.propagationView(): Propagator {
    if (variables.reals.isNotEmpty()) return NoPropagator
    affinePropagationView()?.let { return it }
    val inputBooleans = operands.flatMap { it.references.toList() }.filter(Term::isBool)
        .map { Lit.variable(Term.lit(it)) }.distinct()
    return object : Propagator {
        override fun propagate(state: PropagationState, factorId: Int): Boolean {
            if (variables.ints.any { state.intDomains[it].min != state.intDomains[it].max } ||
                inputBooleans.any { state.boolValues[it] == null }
            ) {
                return true
            }
            val holds = collisions(
                { bigIntOf(state.intDomains[it].min) },
                { requireNotNull(state.boolValues[it]) },
                { error("finite distinct operand has a real coordinate") },
            ) == 0
            return if (activator == LinearRow.ALWAYS) holds else state.pinLit(Lit.make(activator, holds))
        }
    }
}
