package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// The native lane's incumbent cutoff `Σ weights(k)·bool(vars(k)) ≤ bound` over an all-Boolean objective: the one
// constraint the native engine holds besides clauses. With `floor = Σ min(weights(k), 0)`, it reads
// `penalty ≤ bound − floor`, where the penalty sums the magnitude of each term off its minimizing value; the trail's
// reversible objective counter carries that sum. It holds nothing until the first [tighten], and the bound only
// tightens, so a reason that suffices under the bound in force when it was made suffices under every later one.
internal class NativeObjectiveCutoff(
    private val state: PropagationState,
    private val terms: CutoffBoolTerms,
    private val weightsByVar: LongArray,
) {
    private val floor: BigInt = terms.weights.fold(BIG_ZERO) { total, w -> if (w < 0L) total + bigIntOf(w) else total }
    private val magnitudes: BigInt = terms.weights.fold(BIG_ZERO) { total, w -> total + bigIntOf(w).abs() }

    // The counter reads `floor + penalty` while it tracks exactly these terms and their magnitudes fit in 64 bits.
    private val counted = magnitudes.fitsLong() && state.installObjectiveBoolBound(weightsByVar) &&
        state.objectiveBoolBoundTracks(weightsByVar)
    private val compactFloor = if (counted) floor.toLongExact() else 0L

    var bound: BigInt? = null
        private set

    // `penalty ≤ limit`. The limit runs in words while `|limit| + Σ |weights|` fits, so the slack and each overshoot do
    // too; otherwise each check sums the penalty exactly.
    private var compact = false
    private var compactLimit = 0L
    private var exactLimit = BIG_ZERO

    // Every term in `terms.byWeight[0, assignedPrefix)` is assigned. A check only extends the prefix past assigned
    // terms and its own pins, and the cell is trailed after those pins, so an undo restores a prefix whose terms all
    // stand.
    private val assignedPrefix = RevInt(state, 0)

    // Exact checks run only when a term left its minimizing value in `boolPinOrder[scanned, size)` or the bound moved.
    private var scanned = 0
    private var exactPending = false
    private var lastConflictExcess = 0L

    // Hold `Σ terms ≤ next`; false when [next] does not tighten the bound in force.
    fun tighten(next: BigInt): Boolean {
        val current = bound
        if (current != null && next >= current) return false
        bound = next
        val limit = next - floor
        compact = counted && (limit.abs() + magnitudes).fitsLong()
        if (compact) compactLimit = limit.toLongExact() else exactLimit = limit
        exactPending = true
        return true
    }

    // Undo truncated the pin trail, which a later exact check scans from.
    fun retract() {
        if (scanned > state.boolPinOrder.size) scanned = state.boolPinOrder.size
    }

    // Runs once the clause queue is empty. False on a conflict, recorded as the native conflict reason, and on
    // cancellation, which sets `runCancelled`.
    fun propagate(cancellation: ExecutionControl): Boolean {
        if (bound == null) return true
        if (compact) {
            val slack = compactLimit - (state.objectiveBoolLowerBound() - compactFloor)
            if (slack < 0L) return conflict(-slack - 1L)
            return pinHeavierThan(slack, cancellation)
        }
        if (!exactDue()) return true
        var penalty = BIG_ZERO
        for (k in terms.vars.indices) {
            if (stopRequested(cancellation, k)) {
                exactPending = true
                state.runCancelled = true
                return false
            }
            if (terms.off(state, k)) penalty += bigIntOf(terms.weights[k]).abs()
        }
        val slack = exactLimit - penalty
        if (slack < BIG_ZERO) return conflict(cutoffExcess(-slack - BIG_ONE))
        // No magnitude exceeds 2^63, so a slack past 64 bits pins nothing.
        if (!slack.fitsLong()) return true
        return pinHeavierThan(slack.toLongExact(), cancellation)
    }

    private fun exactDue(): Boolean {
        val trail = state.boolPinOrder
        var due = exactPending
        while (!due && scanned < trail.size) {
            val v = trail[scanned++]
            val w = if (v < weightsByVar.size) weightsByVar[v] else 0L
            due = w != 0L && state.boolValueAt(v) == (w > 0L)
        }
        scanned = trail.size
        exactPending = false
        return due
    }

    // The terms come heaviest first, so the scan stops at the first that fits the slack.
    private fun pinHeavierThan(slack: Long, cancellation: ExecutionControl): Boolean {
        val order = terms.byWeight
        var next = assignedPrefix.value
        var visited = 0
        while (next < order.size) {
            val k = order[next]
            val magnitude = terms.magnitude(k).toULong()
            if (magnitude <= slack.toULong()) break
            if (stopRequested(cancellation, visited++)) {
                assignedPrefix.set(next)
                state.runCancelled = true
                return false
            }
            if (!state.boolAssignedAt(terms.vars[k])) pin(k, (magnitude - slack.toULong() - 1uL).toLong())
            next++
        }
        assignedPrefix.set(next)
        return true
    }

    // Root pins are facts; any other records only the term and its overshoot, and analysis builds the reason.
    private fun pin(k: Int, excess: Long) {
        val level = state.levelToDecisionVar.size
        state.currentFactor = -1
        state.currentLevel = level
        val stores = state.booleanReasons.storesAntecedents
        val reason = if (level == 0 || !stores) null else state.objectiveCutoffReason(k, excess)
        check(state.pinBool(terms.vars[k], terms.weights[k] < 0L, reason))
    }

    private fun conflict(excess: Long): Boolean {
        val currentLevel = state.levelToDecisionVar.size
        state.nativeConflictPbRow = -1
        // Under a repair binding, cutoff conflicts step back chronologically without learning, so skip premises.
        if (state.bindingLearnedFloor >= 0) {
            state.nativeConflictReason = null
            state.nativeCutoffConflict = true
            state.conflictLevels = if (currentLevel > 0) intArrayOf(currentLevel) else emptyIntArray()
            return false
        }
        lastConflictExcess = excess
        val levels = IntHashSet()
        for (k in terms.vars.indices) {
            state.work++
            if (!terms.off(state, k)) continue
            val level = state.booleanReasons.levelAt(terms.vars[k])
            if (level > 0) levels.add(level)
        }
        state.nativeConflictReason = null
        state.nativeCutoffConflict = true
        state.conflictLevels = levels.toIntArray()
        return false
    }

    fun conflictLevel(): Int {
        var max = 0
        for (k in terms.vars.indices) {
            if (!terms.off(state, k)) continue
            val level = state.booleanReasons.levelAt(terms.vars[k])
            if (level > max) max = level
        }
        return max
    }

    // Lazily builds the lifted clausal conflict reason when clausal analysis runs.
    fun conflictClause(): IntArray {
        val out = IntArrayList()
        terms.premises(state, -1, state.levelToDecisionVar.size, -1, lastConflictExcess, out)
        return out.toIntArray()
    }

    // Loads `Σ |weights(k)|·minimizingLiteral(k) ≥ magnitudes − (bound − floor)` into [target].
    fun loadArithmeticReason(target: PbAccumulator, budget: ArithmeticLearningBudget): Boolean {
        val current = bound ?: return false
        val limit = current - floor
        val degree = magnitudes - limit
        if (degree <= BIG_ZERO) return false
        val n = terms.vars.size
        budget.spend(work = n.toLong(), bytes = n.toLong() * 40L)
        val literals = IntArray(n) { terms.minimizingLiteral(it) }
        val weights = Array(n) { bigIntOf(terms.weights[it]).abs() }
        return target.loadPb(weights, literals, degree)
    }

    // The terms of a pin made at [atTrail] on [atLevel], less [term] itself, within the overshoot it recorded.
    fun explain(term: Int, excess: Long, atTrail: Int, atLevel: Int): IntArray {
        val out = IntArrayList()
        terms.premises(state, atTrail, atLevel, term, excess, out)
        return out.toIntArray()
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.owned(this, OBJECT_BYTES, true)
        sample.owned(terms.vars, terms.vars.size.toLong() * Int.SIZE_BYTES, true)
        sample.owned(terms.weights, terms.weights.size.toLong() * Long.SIZE_BYTES, true)
        sample.owned(terms.byWeight, terms.byWeight.size.toLong() * Int.SIZE_BYTES, true)
    }

    private fun stopRequested(cancellation: ExecutionControl, count: Int): Boolean {
        if (cancellation === ExecutionControl.Never) return false
        val due = cancellation.stopPolling?.due(1) ?: ((count and CANCEL_POLL_MASK) == 0)
        return due && cancellation()
    }

    private companion object {
        const val CANCEL_POLL_MASK = 0xFFF
        const val OBJECT_BYTES = 96L
    }
}
