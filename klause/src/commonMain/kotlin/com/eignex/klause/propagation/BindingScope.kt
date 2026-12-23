package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList

// A repair binding conditions everything learned under it: facts at or below [top] are the binding's, so analysis
// drops them and whatever is admitted from here on holds only while the binding does.
internal fun PropagationState.beginBindingScope(top: Int) {
    check(top > 0 && bindingLearnedFloor < 0)
    bindingTop = top
    bindingLearnedFloor = learned.size
    nativeEngine?.beginBindingScope()
}

// Retires every own derivation admitted under the binding: learned clauses, units, pseudo-Boolean and integer rows
// alike, in one pass from the newest row down to the floor. A row already retired and reclaimed meanwhile reads as
// retired. Peer imports, structural channeling and permanent rows, the cutoff row among them, were never conditioned
// on the binding and stay. The caller has retracted every level at which a scoped row could be a reason, so no trail
// slot names a retired row.
internal fun PropagationState.endBindingScope() {
    val floor = bindingLearnedFloor
    if (floor < 0) return
    bindingTop = 0
    bindingLearnedFloor = -1
    bindingStale = false
    nativeEngine?.endBindingScope()
    var retired = false
    var units = false
    var attached = false
    var index = learned.size - 1
    while (index >= floor) {
        work++
        if (index != objectiveCutoffIndex && !learned.retiredOf(index) &&
            learned.store[index, GeneralLearnedRows.PERMANENT] == 0 &&
            learned.store[index, GeneralLearnedRows.ORIGIN] == OWN_ORIGIN
        ) {
            check(learned.store[index, GeneralLearnedRows.BOOL_REASONS] == 0)
            if (learned.store[index, GeneralLearnedRows.STAGES] and 4 != 0) attached = true
            val propagator = learned.store[index]
            learned.retire(index, learnedKind(index))
            if (propagator is ClausePropagator) {
                forgetDeferredClause(propagator.literals)
                if (propagator.literals.size == 1) units = true
            }
            if (propagator is WatchedPseudoBooleanPropagator) generalPbRows?.retireFactor(baseFactorCount + index)
            if (propagator is LearnedIntegerPropagator) {
                val rows = checkNotNull(learned.integerRows)
                rows.unlink(propagator)
                if (rows.isEmpty()) learned.integerRows = null
            }
            learned.store[index] = RetiredLearnedPropagator
            learned.store.setPayload(index, null)
            retired = true
        }
        index--
    }
    if (!retired) return
    learned.capRanking.invalidateRetiredHandles()
    if (units) dropRetiredFactors(learned.units)
    if (attached) dropRetiredFactors(learned.pendingAttach)
    learned.unitsPending = learned.units.size > 0
}

private fun PropagationState.dropRetiredFactors(factors: IntArrayList) {
    var kept = 0
    for (i in 0 until factors.size) {
        work++
        if (!learned.retiredOf(factors[i] - baseFactorCount)) factors[kept++] = factors[i]
    }
    factors.truncateTo(kept)
}

// A clause built outside conflict analysis while a binding is in force, such as an LP nogood, gets the same treatment
// analysis gives its own: false literals at or below the top are dropped, and one true there satisfies the clause
// for the whole binding, so null comes back. Outside a binding the clause comes back unchanged.
internal fun PropagationState.bindingScopedClause(literals: IntArray): IntArray? {
    val top = bindingTop
    if (bindingLearnedFloor < 0) return literals
    var kept = 0
    val out = IntArray(literals.size)
    for (literal in literals) {
        work++
        val truth = litTruth(literal)
        val variable = Lit.variable(literal)
        val level = when {
            truth == null -> Int.MAX_VALUE
            variable < problem.numBoolVars -> booleanReasons.levelAt(variable)
            else -> atomLevelForConflict(variable - problem.numBoolVars)
        }
        if (level <= top) {
            if (truth == true) return null
        } else {
            out[kept++] = literal
        }
    }
    return if (kept == out.size) literals else out.copyOf(kept)
}
