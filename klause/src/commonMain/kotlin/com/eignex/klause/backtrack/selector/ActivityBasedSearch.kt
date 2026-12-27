package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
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
    private var heap: IndexedMaxHeap? = null
    private var lastSession: PropagationSession? = null
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0
    private val pickSkipBuffer = IntArrayList(16)

    override val tracksUnassign: Boolean get() = true

    private fun ensureSized(session: PropagationSession, numBool: Int, numInt: Int) {
        if (heap != null && numBoolCached == numBool && numIntCached == numInt) return
        heap = IndexedMaxHeap.fullWithUniformKey(numBool + numInt, 1.0)
        lastSession = session
        numBoolCached = numBool
        numIntCached = numInt
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val problem = session.problem
        ensureSized(session, problem.numBoolVars, problem.numIntVars)
        val h = requireNotNull(heap)
        if (session !== lastSession) {
            lastSession = session
            restoreAllHeapIds(h, numBoolCached + numIntCached)
        }
        return pickByActivityWithDomDivider(
            heap = h,
            session = session,
            numBool = numBoolCached,
            numInt = numIntCached,
            skip = pickSkipBuffer,
        )
    }

    override fun onUnassign(varRef: VarRef) {
        when (varRef) {
            is VarRef.Bool -> onUnassignBool(varRef.varId)
            is VarRef.IntVar -> onUnassignInt(varRef.varId)
        }
    }

    override fun onUnassignBool(varId: Int) {
        val h = heap ?: return
        if (varId in 0 until numBoolCached && !h.contains(varId)) h.restore(varId)
    }

    override fun onUnassignInt(varId: Int) {
        val h = heap ?: return
        if (varId in 0 until numIntCached) {
            val id = numBoolCached + varId
            if (!h.contains(id)) h.restore(id)
        }
    }

    override fun onPropagation(implied: PropagationResult.Implied) {
        val h = heap ?: return
        implied.forEachBool { id, _ ->
            if (id < numBoolCached) h.updateKey(id, h.keyOf(id) + increment)
        }
        implied.forEachInt { id, _ ->
            if (id < numIntCached) {
                val combined = numBoolCached + id
                h.updateKey(combined, h.keyOf(combined) + increment)
            }
        }
    }

    override fun onCommit(varRef: VarRef) {
        // Implicit decay as in VSIDS: growing the increment divides every prior activity by `decay`.
        increment /= decay
        if (increment > rescaleThreshold) rescaleAll()
    }

    override fun onRestart() {
        if (resetOnRestart) {
            val h = heap ?: return
            restoreAllHeapIds(h, numBoolCached + numIntCached)
            h.resetAllKeysInIdOrder(1.0)
            increment = 1.0
        }
    }

    private fun rescaleAll() {
        val h = heap ?: return
        h.scaleKeys(1.0 / rescaleThreshold)
        increment *= 1.0 / rescaleThreshold
    }
}
