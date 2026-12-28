package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.DecisionHeap
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

// Activity-based search (Michel and Van Hentenryck, "Activity-Based Search for Black-Box Constraint
// Programming Solvers", CPAIOR 2012, https://doi.org/10.1007/978-3-642-29828-8_15): `argmax activity(v) /
// dom(v)`. Only variables forced into singletons are bumped; partial domain reductions do not contribute.
internal class ActivityBasedSearch(
    private val decay: Double = 0.999,
    private val resetOnRestart: Boolean = false,
    private val rescaleThreshold: Double = 1e100,
) : VariableSelector,
    SelectorConfigKeyed,
    PrimitiveUnassignSelector {

    init {
        require(decay in 0.5..0.9999) { "ABS decay must be in 0.5..0.9999, got $decay" }
    }

    override fun fresh() = ActivityBasedSearch(decay, resetOnRestart, rescaleThreshold)

    override fun configKey(): Any =
        listOf("ActivityBasedSearch", decay.toBits(), resetOnRestart, rescaleThreshold.toBits())

    private var increment: Double = 1.0

    // Combined bool+int heap keyed on raw activity; the dom(v) divider applies at pick time.
    private var tier: DecisionHeap? = null
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0
    private val pickSkipBuffer = IntArrayList(16)

    override val tracksUnassign: Boolean get() = true

    private fun tierFor(session: PropagationSession): DecisionHeap {
        val numBool = session.problem.numBoolVars
        val numInt = session.problem.numIntVars
        tier?.let { if (numBoolCached == numBool && numIntCached == numInt) return it }
        numBoolCached = numBool
        numIntCached = numInt
        val heap = IndexedMaxHeap.fullWithUniformKey(numBool + numInt, 1.0)
        return DecisionHeap(heap, 0, numBool, numInt, session.branchingState).also { tier = it }
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val tier = tierFor(session)
        tier.adopt(session.branchingState)
        return tier.pickPerValue(session, pickSkipBuffer)
    }

    override fun onUnassign(varRef: VarRef) {
        tier?.offer(varRef)
    }

    override fun onUnassignBool(varId: Int) {
        tier?.offerBool(varId)
    }

    override fun onUnassignInt(varId: Int) {
        tier?.offerInt(varId)
    }

    override fun onPropagation(implied: PropagationResult.Implied) {
        val tier = tier ?: return
        implied.forEachBool { id, _ -> tier.raiseBool(id, increment) }
        implied.forEachInt { id, _ -> tier.raiseInt(id, increment) }
    }

    override fun onCommit(varRef: VarRef) {
        // Implicit decay as in VSIDS: growing the increment divides every prior activity by `decay`.
        increment /= decay
        if (increment > rescaleThreshold) rescaleAll()
    }

    override fun onRestart() {
        if (resetOnRestart) {
            val tier = tier ?: return
            tier.restoreAll()
            tier.heap.resetAllKeysInIdOrder(1.0)
            increment = 1.0
        }
    }

    private fun rescaleAll() {
        val tier = tier ?: return
        tier.heap.scaleKeys(1.0 / rescaleThreshold)
        increment *= 1.0 / rescaleThreshold
    }
}
