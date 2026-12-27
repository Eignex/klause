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
    val rootLevel: Int,
    private val applyNode: (BnbNode) -> Boolean?,
) {
    private val active = BnbPath()
    private val levels = IntArrayList()

    // Earliest 1-based path length carrying cutoff-relative reduced-cost pins, or Int.MAX_VALUE if none.
    private var cutoffPinDepth = Int.MAX_VALUE

    val path: List<BnbNode> get() = active.held
    val hasCutoffPins: Boolean get() = cutoffPinDepth <= path.size

    // How many nodes of the path before the last `syncTo` are also on the path to its target.
    val sharedNodes: Int get() = active.sharedNodes

    // Move the session to `target` via the lowest common ancestor. Returns false when a node on the way conflicts and
    // null when stopped or interrupted; the session then holds the path down to the last node that stands.
    fun syncTo(target: BnbNode, stop: ExecutionControl): Boolean? = active.move(
        target, keepConflict = false,
        retract = { shared, _ ->
            if (shared < cutoffPinDepth) cutoffPinDepth = Int.MAX_VALUE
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

    // Keep the pins made since the last `syncTo` for the subtree of the node the session holds.
    fun retainPins(cutoffRelative: Boolean = false) {
        if (!levels.isEmpty()) {
            levels[levels.size - 1] = session.decisionLevel
            if (cutoffRelative && path.size < cutoffPinDepth) {
                cutoffPinDepth = path.size
            }
        }
    }

    // Pop `session` back to `rootLevel`, undoing every branch decision and reduced-cost pin.
    fun popToRoot() {
        clear()
        session.popToLevel(rootLevel)
    }

    fun clear() {
        active.clear()
        levels.clear()
        cutoffPinDepth = Int.MAX_VALUE
    }

    private fun heldLevel(): Int = if (levels.isEmpty()) rootLevel else levels[levels.size - 1]
}

// Whether `change` already contradicts `variable`'s standing value in `this` session.
internal fun PropagationSession.contradictsBoolBound(variable: Int, change: BnbBoundChange): Boolean {
    val bound = change.bound.value
    val desired = if (change.upper) {
        when {
            bound < BigFraction.ZERO || (change.strict && bound == BigFraction.ZERO) -> return true
            bound < BigFraction.ONE || (change.strict && bound == BigFraction.ONE) -> false
            else -> return false
        }
    } else {
        when {
            bound > BigFraction.ONE || (change.strict && bound == BigFraction.ONE) -> return true
            bound > BigFraction.ZERO || (change.strict && bound == BigFraction.ZERO) -> true
            else -> return false
        }
    }
    val current = boolValue(variable)
    return current != null && current != desired
}

// Whether `change` already contradicts `variable`'s standing integer domain in `this` session.
internal fun PropagationSession.contradictsIntBound(variable: Int, change: BnbBoundChange): Boolean {
    val bound = change.bound.value
    val domain = intDomain(variable)
    if (change.upper) {
        val floor = bound.floorLongOrNull()
        val hi = when {
            floor != null -> if (change.strict && bound.isInteger) {
                if (floor == Long.MIN_VALUE) return true else floor - 1L
            } else floor
            bound.signum() < 0 -> return true
            else -> domain.max
        }
        return hi < domain.min
    }
    val ceil = bound.ceilLongOrNull()
    val lo = when {
        ceil != null -> if (change.strict && bound.isInteger) {
            if (ceil == Long.MAX_VALUE) return true else ceil + 1L
        } else ceil
        bound.signum() > 0 -> return true
        else -> domain.min
    }
    return lo > domain.max
}

// An interrupted pin leaves an unfinished domain mutation. Stop before taking another decision.
internal fun PropagationSession.pinColumnBound(
    variable: Int,
    boolean: Boolean,
    change: BnbBoundChange,
    onUnsat: ((PropagationResult.Unsat) -> Unit)? = null,
): Boolean? {
    val stands = if (boolean) {
        pinBoolBound(variable, change, onUnsat) ?: return true
    } else {
        pinIntBound(variable, change, onUnsat)
    }
    if (!stands) return false
    return if (fixpointCancelled) null else true
}

// Pin the values `change` leaves to a Boolean and propagate. Returns false on a conflict and null when the change
// excludes neither value.
internal fun PropagationSession.pinBoolBound(
    variable: Int,
    change: BnbBoundChange,
    onUnsat: ((PropagationResult.Unsat) -> Unit)? = null,
): Boolean? {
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
    if (current != null) return current == desired
    val result = pinBool(variable, desired)
    if (result is PropagationResult.Unsat) {
        onUnsat?.invoke(result)
        return false
    }
    return true
}

// Pin the integers `change` leaves to a variable and propagate. Returns false on a conflict.
internal fun PropagationSession.pinIntBound(
    variable: Int,
    change: BnbBoundChange,
    onUnsat: ((PropagationResult.Unsat) -> Unit)? = null,
): Boolean {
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
            else -> {
                val result = pinIntAtMost(variable, hi)
                if (result is PropagationResult.Unsat) {
                    onUnsat?.invoke(result)
                    false
                } else {
                    true
                }
            }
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
        else -> {
            val result = pinIntAtLeast(variable, lo)
            if (result is PropagationResult.Unsat) {
                onUnsat?.invoke(result)
                false
            } else {
                true
            }
        }
    }
}
