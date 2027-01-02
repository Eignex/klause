package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbDiscreteTrail
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbPath
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Keeps `session` at one node of the tree: the path it holds from the root, and the decision level it reached at each
// node of that path. `applyNode` pins what one node decides. It returns false on a conflict and null when propagation
// was interrupted.
@InternalKlauseApi
class BnbCpTrail(
    private val session: PropagationSession,
    val rootLevel: Int = session.decisionLevel,
    private val graph: SpatialExpressionGraph? = null,
    private val applyNode: (BnbNode) -> Boolean? = { step ->
        pinGraphBounds(session, checkNotNull(graph), step.boundChanges)
    },
) : BnbDiscreteTrail {
    private val active = BnbPath()
    private val levels = IntArrayList()

    val path: List<BnbNode> get() = active.held

    // How many nodes of the path before the last `syncTo` are also on the path to its target.
    val sharedNodes: Int get() = active.sharedNodes

    override fun holdsNode(node: BnbNode): Boolean = path.lastOrNull() === node

    // Move the session to `target` via the lowest common ancestor. Returns false when a node on the way conflicts and
    // null when stopped or interrupted; the session then holds the path down to the last node that stands.
    override fun syncTo(node: BnbNode, stop: ExecutionControl): Boolean? = active.move(
        node, keepConflict = false,
        retract = { shared, _ ->
            levels.truncateTo(shared)
            session.popToLevel(heldLevel())
            true
        },
    ) { step ->
        if (stop()) return@move null
        val applied = applyNode(step)
        if (applied == true) levels.add(session.decisionLevel) else session.popToLevel(heldLevel())
        applied
    }

    override fun applyBounds(changes: List<BnbBoundChange>): Boolean? =
        pinGraphBounds(session, checkNotNull(graph), changes)

    // Keep the pins made since the last `syncTo` for the subtree of the node the session holds.
    override fun retainPins() {
        if (!levels.isEmpty()) levels[levels.size - 1] = session.decisionLevel
    }

    override fun boolValue(boolVarId: Int): Boolean? = session.boolValue(boolVarId)

    override fun intMin(intVarId: Int): Long = session.intDomain(intVarId).min

    override fun intMax(intVarId: Int): Long = session.intDomain(intVarId).max

    fun clear() {
        active.clear()
        levels.clear()
    }

    override fun close() {
        clear()
        session.releaseRetainedState()
    }

    private fun heldLevel(): Int = if (levels.isEmpty()) rootLevel else levels[levels.size - 1]
}

internal fun spatialCpTrailOpener(
    bakedFinite: BakedProblem?,
    assumptions: Assumptions,
    graph: SpatialExpressionGraph,
): ((ExecutionControl) -> BnbDiscreteTrail?)? {
    val baked = bakedFinite ?: return null
    return { stop ->
        val session = PropagationSession(baked, stop)
        if (session.isUnsatAtRoot || session.seed(assumptions) is PropagationResult.Unsat) {
            session.releaseRetainedState()
            null
        } else {
            BnbCpTrail(session, graph = graph)
        }
    }
}

private fun pinGraphBounds(
    session: PropagationSession,
    graph: SpatialExpressionGraph,
    changes: List<BnbBoundChange>,
): Boolean? {
    for (change in changes) {
        val spec = graph.columns[change.column]
        val variable = when (spec.kind) {
            BnbColumnKind.REAL -> continue
            BnbColumnKind.BOOLEAN -> spec.boolVarId
            BnbColumnKind.INTEGER -> spec.intVarId
        }
        if (variable < 0) continue
        val applied = session.pinColumnBound(variable, spec.kind == BnbColumnKind.BOOLEAN, change)
        if (applied != true) return applied
    }
    return true
}

// The Boolean value `this` leaves goes to `take`; empty answers `empty`, unrestricted answers `free`.
private inline fun <T> BnbBoundChange.restrictBool(empty: T, free: T, take: (Boolean) -> T): T = if (upper) {
    when {
        bound < BigFraction.ZERO || (strict && bound == BigFraction.ZERO) -> empty
        bound < BigFraction.ONE || (strict && bound == BigFraction.ONE) -> take(false)
        else -> free
    }
} else {
    when {
        bound > BigFraction.ONE || (strict && bound == BigFraction.ONE) -> empty
        bound > BigFraction.ZERO || (strict && bound == BigFraction.ZERO) -> take(true)
        else -> free
    }
}

// The integer limit `this` puts inside `domain` goes to `take`; empty answers `empty`, unrestricted answers `free`.
private inline fun <T> BnbBoundChange.restrictInt(domain: IntDomain, empty: T, free: T, take: (Long) -> T): T {
    val open = strict && bound.isInteger
    if (upper) {
        val floor = bound.floorLongOrNull() ?: return if (bound.signum() < 0) empty else free
        if (open && floor == Long.MIN_VALUE) return empty
        val limit = if (open) floor - 1L else floor
        return if (limit < domain.min) empty else if (limit >= domain.max) free else take(limit)
    }
    val ceil = bound.ceilLongOrNull() ?: return if (bound.signum() > 0) empty else free
    if (open && ceil == Long.MAX_VALUE) return empty
    val limit = if (open) ceil + 1L else ceil
    return if (limit > domain.max) empty else if (limit <= domain.min) free else take(limit)
}

// An interrupted pin leaves an unfinished domain mutation. Stop before taking another decision.
internal fun PropagationSession.pinColumnBound(variable: Int, boolean: Boolean, change: BnbBoundChange): Boolean? {
    val stands = if (boolean) {
        change.restrictBool(empty = false, free = null) { value ->
            boolValue(variable)?.let { it == value } ?: (pinBool(variable, value) !is PropagationResult.Unsat)
        } ?: return true
    } else pinIntBound(variable, change)
    return if (!stands) false else if (fixpointCancelled) null else true
}

// Pin the integers `change` leaves to a variable and propagate. Returns false on a conflict.
@InternalKlauseApi
fun PropagationSession.pinIntBound(variable: Int, change: BnbBoundChange): Boolean =
    change.restrictInt(intDomain(variable), empty = false, free = true) { limit ->
        val res = if (change.upper) pinIntAtMost(variable, limit) else pinIntAtLeast(variable, limit)
        res !is PropagationResult.Unsat
    }
