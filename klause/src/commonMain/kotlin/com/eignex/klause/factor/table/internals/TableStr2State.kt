package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevLongArray
import com.eignex.klause.propagation.RevRef
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.funded

// STR2 sparse-set propagation state.
internal class TableStr2State(
    val validTuples: IntArray,
    numValidInit: Int,
    private val state: PropagationState,
    private val xs: IntArray,
    val index: ExtensionalSupportIndex?,
) {
    private val startedCell = RevInt(state, 0)
    var started: Boolean
        get() = startedCell.value == 1
        set(value) = startedCell.set(if (value) 1 else 0)
    private val numValidCell = RevInt(state, numValidInit)
    var numValid: Int
        get() = numValidCell.value
        set(value) = numValidCell.set(value)

    val live: RevLongArray? = index?.let { RevLongArray(state, (numValidInit + 63) ushr 6) }

    // The bitmap describes the domains at the completed sweep. Trail these
    // baselines with its started marker so undo can restore indexed filtering,
    // even above the branch where the payload first acquired a live bitmap.
    private val baseline = if (index == null) null else Array(xs.size) { RevRef(state, state.intDomains[xs[it]]) }
    private var sweepDomains: Array<IntDomain>? = null
    private var clearRows = false

    var resumeNext: Boolean = false
    var pausedSweep: TablePausedSweep? = null

    fun ensurePausedSweep(): TablePausedSweep = pausedSweep ?: TablePausedSweep(xs).also { pausedSweep = it }

    fun beginSweep(): Boolean = beginSweepImpl { state.checkFiniteWork() }

    suspend fun SequenceScope<Boolean?>.beginSweepFunded(): Boolean =
        beginSweepImpl { funded { state.checkFiniteWork() } }

    private inline fun beginSweepImpl(poll: () -> Unit): Boolean {
        var changedValues = 0L
        if (started && index != null) {
            val prior = requireNotNull(baseline)
            for (col in xs.indices) {
                poll()
                val domain = prior[col].value
                if (domain !== state.intDomains[xs[col]]) {
                    changedValues += index.columns[col].valueCount(domain.min, domain.max)
                }
            }
        }
        clearRows = started && live != null && numValid < maxOf(TABLE_STR2_DELTA_MIN_WORK, live.size * 2)
        val delta = started && index != null && !clearRows && changedValues * 2 <= numValid.toLong() * xs.size
        if (delta) filterDeltaImpl(poll)
        sweepDomains = if (index == null) null else Array(xs.size) {
            poll()
            state.intDomains[xs[it]]
        }
        return delta
    }

    fun rejectRow(row: Int) {
        if (!clearRows) return
        val live = requireNotNull(live)
        val word = row ushr 6
        live[word] = live[word] and (1L shl (row and 63)).inv()
    }

    private inline fun filterDeltaImpl(poll: () -> Unit) {
        val live = live ?: return
        val index = index ?: return
        val baseline = requireNotNull(baseline)
        val killed = LongArray(live.size)
        for (col in xs.indices) {
            poll()
            val prior = baseline[col].value
            val current = state.intDomains[xs[col]]
            if (prior === current) continue
            index.columns[col].forEachValue(prior.min, prior.max) { value, bucket ->
                poll()
                if (value in prior && value !in current) {
                    index.columns[col].forEachWord(bucket, { word, mask ->
                        killed[word] = killed[word] or mask
                    }) { poll() }
                }
            }
        }
        for (word in killed.indices) {
            poll()
            if (killed[word] != 0L) live[word] = live[word] and killed[word].inv()
        }
    }

    fun rebuildLive() = rebuildLiveImpl { state.checkFiniteWork() }

    suspend fun SequenceScope<Boolean?>.rebuildLiveFunded() = rebuildLiveImpl { funded { state.checkFiniteWork() } }

    private inline fun rebuildLiveImpl(poll: () -> Unit) {
        if (clearRows) return
        val live = live ?: return
        val words = LongArray(live.size)
        for (i in 0 until numValid) {
            poll()
            val row = validTuples[i]
            words[row ushr 6] = words[row ushr 6] or (1L shl (row and 63))
        }
        for (word in words.indices) {
            poll()
            live[word] = words[word]
        }
    }

    fun commit() = commitImpl { state.checkFiniteWork() }

    suspend fun SequenceScope<Boolean?>.commitFunded() = commitImpl { funded { state.checkFiniteWork() } }

    private inline fun commitImpl(poll: () -> Unit) {
        baseline?.let { domains ->
            val swept = requireNotNull(sweepDomains)
            for (col in xs.indices) {
                poll()
                if (domains[col].value !== swept[col]) domains[col].set(swept[col])
            }
        }
        sweepDomains = null
        started = true
    }

    fun baselineMatches(visit: () -> Boolean): Boolean {
        val domains = baseline ?: return false
        for (col in xs.indices) {
            if (!visit() || domains[col].value !== state.intDomains[xs[col]]) return false
        }
        return true
    }
}

// Holds a table sweep paused across short grants. Unrelated wakes keep the pass alive; undo or any
// change to this table's own domains drops it so the next fire restarts cleanly.
internal class TablePausedSweep(private val xs: IntArray) : Trailed {
    var steps: Iterator<Boolean?>? = null
        private set
    private val expectedDomains = arrayOfNulls<IntDomain>(xs.size)
    private var trail = 0
    private var propagations = 0L
    private var level = 0
    private var logging = false
    private var dirtyInts = 0

    fun snapshotDomains(state: PropagationState) {
        for (col in xs.indices) expectedDomains[col] = state.intDomains[xs[col]]
    }

    fun recordOwnDomain(variable: Int, domain: IntDomain) {
        for (col in xs.indices) {
            if (xs[col] == variable) expectedDomains[col] = domain
        }
    }

    fun valid(state: PropagationState, factorId: Int): Boolean {
        if (steps == null || state.currentLevel != level || state.undoLogging != logging || state.undo.size < trail) {
            return false
        }
        val unchanged = state.propagations == propagations && state.undo.size == trail &&
            state.dirtyInts.size == dirtyInts && !state.hasIntEventDirtyVars(factorId)
        return unchanged || xs.indices.all { col -> state.intDomains[xs[col]] === expectedDomains[col] }
    }

    fun advance(state: PropagationState, pass: Iterator<Boolean?>): Boolean {
        val result = pass.next()
        if (result != null) {
            drop()
            return result
        }
        if (steps == null && state.undoLogging) state.logReversible(this)
        steps = pass
        trail = state.undo.size
        propagations = state.propagations
        level = state.currentLevel
        logging = state.undoLogging
        dirtyInts = state.dirtyInts.size
        throw FinitePropagationInterrupted()
    }

    fun drop() {
        steps = null
    }

    override fun restore() = drop()
}
