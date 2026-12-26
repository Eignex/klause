package com.eignex.klause.bnb

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Keeps `session` at one node of the tree: the path it holds from the root, and the decision level it reached at each
// node of that path. `applyNode` pins what one node decides. It returns false on a conflict and null when propagation
// was interrupted.
internal class BnbCpTrail(
    private val session: PropagationSession,
    private val rootLevel: Int,
    private val applyNode: (BnbNode) -> Boolean?,
) {
    private val nodes = ArrayList<BnbNode>()
    private val levels = IntArrayList()

    val path: List<BnbNode> get() = nodes

    // How many nodes of the path before the last `syncTo` are also on the path to its target.
    var sharedNodes: Int = 0
        private set

    // Move the session to `target` via the lowest common ancestor. Returns false when a node on the way conflicts and
    // null when stopped or interrupted; the session then holds the path down to the last node that stands.
    fun syncTo(target: BnbNode, stop: ExecutionControl): Boolean? {
        val targetPath = target.pathFromRoot()
        var shared = 0
        val maxShared = minOf(nodes.size, targetPath.size)
        while (shared < maxShared && nodes[shared] === targetPath[shared]) {
            shared++
        }
        sharedNodes = shared
        while (nodes.size > shared) {
            nodes.removeAt(nodes.lastIndex)
        }
        levels.truncateTo(shared)
        session.popToLevel(heldLevel())
        for (i in shared until targetPath.size) {
            if (stop()) return null
            val step = targetPath[i]
            val applied = applyNode(step)
            if (applied != true) {
                session.popToLevel(heldLevel())
                return applied
            }
            nodes.add(step)
            levels.add(session.decisionLevel)
        }
        return true
    }

    // Keep the pins made since the last `syncTo` for the subtree of the node the session holds.
    fun retainPins() {
        if (!levels.isEmpty()) levels[levels.size - 1] = session.decisionLevel
    }

    // Pop `session` back to `rootLevel`, undoing every branch decision and reduced-cost pin.
    fun popToRoot() {
        nodes.clear()
        levels.clear()
        sharedNodes = 0
        session.popToLevel(rootLevel)
    }

    fun clear() {
        nodes.clear()
        levels.clear()
    }

    private fun heldLevel(): Int = if (levels.isEmpty()) rootLevel else levels[levels.size - 1]
}

// Pin the values `change` leaves to a Boolean and propagate. Returns false on a conflict and null when the change
// excludes neither value.
internal fun PropagationSession.pinBoolBound(variable: Int, change: BnbBoundChange): Boolean? {
    val bound = change.bound.value
    val desired = if (change.upper) {
        when {
            bound < BigFraction.ZERO || (change.strict && bound == BigFraction.ZERO) -> return false
            bound < BigFraction.ONE || (change.strict && bound == BigFraction.ONE) -> false
            else -> return null
        }
    } else {
        when {
            bound > BigFraction.ONE || (change.strict && bound == BigFraction.ONE) -> return false
            bound > BigFraction.ZERO || (change.strict && bound == BigFraction.ZERO) -> true
            else -> return null
        }
    }
    val current = boolValue(variable)
    return if (current != null) current == desired else pinBool(variable, desired) !is PropagationResult.Unsat
}

// Pin the integers `change` leaves to a variable and propagate. Returns false on a conflict.
internal fun PropagationSession.pinIntBound(variable: Int, change: BnbBoundChange): Boolean {
    val bound = change.bound.value
    val domain = intDomain(variable)
    if (change.upper) {
        val floor = bound.floorLongOrNull()
        val hi = when {
            floor != null -> if (change.strict && bound.isInteger) {
                if (floor == Long.MIN_VALUE) return false else floor - 1L
            } else floor
            bound.signum() < 0 -> return false
            else -> domain.max
        }
        return when {
            hi < domain.min -> false
            hi >= domain.max -> true
            else -> pinIntAtMost(variable, hi) !is PropagationResult.Unsat
        }
    }
    val ceil = bound.ceilLongOrNull()
    val lo = when {
        ceil != null -> if (change.strict && bound.isInteger) {
            if (ceil == Long.MAX_VALUE) return false else ceil + 1L
        } else ceil
        bound.signum() > 0 -> return false
        else -> domain.min
    }
    return when {
        lo > domain.max -> false
        lo <= domain.min -> true
        else -> pinIntAtLeast(variable, lo) !is PropagationResult.Unsat
    }
}
