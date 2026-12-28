package com.eignex.klause.bnb

import com.eignex.klause.ir.IntDomain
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

// The Boolean value `this` leaves goes to `take`. A change that excludes both values answers `empty`, one that excludes
// neither `free`.
private inline fun <T> BnbBoundChange.restrictBool(empty: T, free: T, take: (Boolean) -> T): T {
    val limit = bound.value
    return if (upper) {
        when {
            limit < BigFraction.ZERO || (strict && limit == BigFraction.ZERO) -> empty
            limit < BigFraction.ONE || (strict && limit == BigFraction.ONE) -> take(false)
            else -> free
        }
    } else {
        when {
            limit > BigFraction.ONE || (strict && limit == BigFraction.ONE) -> empty
            limit > BigFraction.ZERO || (strict && limit == BigFraction.ZERO) -> take(true)
            else -> free
        }
    }
}

// The integer limit `this` puts inside `domain` goes to `take`. A change that excludes the whole domain answers
// `empty`, one that excludes none of it `free`.
private inline fun <T> BnbBoundChange.restrictInt(domain: IntDomain, empty: T, free: T, take: (Long) -> T): T {
    val number = bound.value
    val open = strict && number.isInteger
    if (upper) {
        val floor = number.floorLongOrNull() ?: return if (number.signum() < 0) empty else free
        if (open && floor == Long.MIN_VALUE) return empty
        val limit = if (open) floor - 1L else floor
        return if (limit < domain.min) empty else if (limit >= domain.max) free else take(limit)
    }
    val ceil = number.ceilLongOrNull() ?: return if (number.signum() > 0) empty else free
    if (open && ceil == Long.MAX_VALUE) return empty
    val limit = if (open) ceil + 1L else ceil
    return if (limit > domain.max) empty else if (limit <= domain.min) free else take(limit)
}

// Whether `change` already contradicts what `this` session holds for `variable`.
internal fun PropagationSession.contradictsColumnBound(
    variable: Int,
    boolean: Boolean,
    change: BnbBoundChange,
): Boolean = if (boolean) {
    change.restrictBool(empty = true, free = false) { value -> boolValue(variable).let { it != null && it != value } }
} else {
    change.restrictInt(intDomain(variable), empty = true, free = false) { false }
}

// An interrupted pin leaves an unfinished domain mutation. Stop before taking another decision.
internal fun PropagationSession.pinColumnBound(
    variable: Int,
    boolean: Boolean,
    change: BnbBoundChange,
    onUnsat: ((PropagationResult.Unsat) -> Unit)? = null,
): Boolean? {
    val stands = if (boolean) {
        change.restrictBool(empty = false, free = null) { value ->
            boolValue(variable)?.let { it == value } ?: pinBool(variable, value).stands(onUnsat)
        } ?: return true
    } else {
        pinIntBound(variable, change, onUnsat)
    }
    if (!stands) return false
    return if (fixpointCancelled) null else true
}

// Pin the integers `change` leaves to a variable and propagate. Returns false on a conflict.
internal fun PropagationSession.pinIntBound(
    variable: Int,
    change: BnbBoundChange,
    onUnsat: ((PropagationResult.Unsat) -> Unit)? = null,
): Boolean = change.restrictInt(intDomain(variable), empty = false, free = true) { limit ->
    (if (change.upper) pinIntAtMost(variable, limit) else pinIntAtLeast(variable, limit)).stands(onUnsat)
}

// Imply what `change` leaves to a variable at the root. Returns false on a conflict.
internal fun PropagationSession.implyColumnBound(variable: Int, boolean: Boolean, change: BnbBoundChange): Boolean =
    if (boolean) {
        change.restrictBool(empty = false, free = true) { value ->
            boolValue(variable)?.let { it == value } ?: implyBool(variable, value).stands()
        }
    } else {
        change.restrictInt(intDomain(variable), empty = false, free = true) { limit ->
            (if (change.upper) implyIntAtMost(variable, limit) else implyIntAtLeast(variable, limit)).stands()
        }
    }

private fun PropagationResult.stands(onUnsat: ((PropagationResult.Unsat) -> Unit)? = null): Boolean {
    if (this !is PropagationResult.Unsat) return true
    onUnsat?.invoke(this)
    return false
}
