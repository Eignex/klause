package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.factor.table.internals.ExtensionalSupportIndex
import com.eignex.klause.factor.table.internals.TABLE_STR2_DELTA_MIN_WORK
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationMark
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevLongArray
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.funded
import com.eignex.util.collections.IntArrayList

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

    // Domains at the last completed sweep. Trailed with `started` so undo restores both
    // indexed delta filtering and unchanged-column skipping above the construction branch.
    private val baseline = RevDomainArray(state, xs)
    private val sweepDomains = arrayOfNulls<IntDomain>(xs.size)
    private var clearRows = false

    var resumeNext: Boolean = false
    var pausedSweep: TablePausedSweep? = null

    fun baselineDomain(col: Int): IntDomain = baseline[col]

    fun recordSweepDomain(col: Int, domain: IntDomain) {
        sweepDomains[col] = domain
    }

    fun ensurePausedSweep(): TablePausedSweep = pausedSweep ?: TablePausedSweep(xs).also { pausedSweep = it }

    fun beginSweep(): Boolean = beginSweepImpl { state.checkFiniteWork() }

    suspend fun SequenceScope<Boolean?>.beginSweepFunded(): Boolean =
        beginSweepImpl { funded { state.checkFiniteWork() } }

    private inline fun beginSweepImpl(poll: () -> Unit): Boolean {
        var changedValues = 0L
        if (started && index != null) {
            for (col in xs.indices) {
                poll()
                val domain = baseline[col]
                if (domain !== state.intDomains[xs[col]]) {
                    changedValues += index.columns[col].valueCount(domain.min, domain.max)
                }
            }
        }
        clearRows = started && live != null && numValid < maxOf(TABLE_STR2_DELTA_MIN_WORK, live.size * 2)
        val delta = started && index != null && !clearRows && changedValues * 2 <= numValid.toLong() * xs.size
        if (delta) filterDeltaImpl(poll)
        if (index != null) {
            for (col in xs.indices) {
                poll()
                sweepDomains[col] = state.intDomains[xs[col]]
            }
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
        val killed = LongArray(live.size)
        for (col in xs.indices) {
            poll()
            val prior = baseline[col]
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

    fun commit() = commitImpl(
        poll = { state.checkFiniteWork() },
        checkStop = { state.finiteWork.check() },
    )

    suspend fun SequenceScope<Boolean?>.commitFunded() = commitImpl(
        poll = { funded { state.checkFiniteWork() } },
        checkStop = { funded { state.finiteWork.check() } },
    )

    private inline fun commitImpl(poll: () -> Unit, checkStop: () -> Unit) {
        if (index != null) {
            for (col in xs.indices) {
                poll()
                val swept = requireNotNull(sweepDomains[col])
                if (baseline[col] !== swept) baseline[col] = swept
            }
        } else {
            for (col in xs.indices) {
                checkStop()
                val swept = requireNotNull(sweepDomains[col])
                if (baseline[col] !== swept) baseline[col] = swept
            }
        }
        started = true
    }

    fun baselineMatches(visit: () -> Boolean): Boolean {
        if (index == null) return false
        for (col in xs.indices) {
            if (!visit() || baseline[col] !== state.intDomains[xs[col]]) return false
        }
        return true
    }

    private class RevDomainArray(
        private val state: PropagationState,
        xs: IntArray,
    ) : Trailed {
        private val data = Array(xs.size) { state.intDomains[xs[it]] }
        private val priorIdx = IntArrayList()
        private val priorVal = ArrayList<IntDomain>()

        operator fun get(i: Int): IntDomain = data[i]

        operator fun set(i: Int, v: IntDomain) {
            if (v === data[i]) return
            if (state.undoLogging) {
                priorIdx.add(i)
                priorVal.add(data[i])
                state.logReversible(this)
            }
            data[i] = v
        }

        override fun restore() {
            val idx = priorIdx.last()
            data[idx] = priorVal.removeAt(priorVal.size - 1)
            priorIdx.truncateTo(priorIdx.size - 1)
        }
    }
}

// Holds a table sweep paused across short grants. Unrelated wakes keep the pass alive; undo or any
// change to this table's own domains drops it so the next fire restarts cleanly.
internal class TablePausedSweep(private val xs: IntArray) : Trailed {
    var steps: Iterator<Boolean?>? = null
        private set
    private val expectedDomains = arrayOfNulls<IntDomain>(xs.size)
    private val mark = PropagationMark()

    fun snapshotDomains(state: PropagationState) {
        for (col in xs.indices) expectedDomains[col] = state.intDomains[xs[col]]
    }

    fun recordOwnDomain(variable: Int, domain: IntDomain) {
        for (col in xs.indices) {
            if (xs[col] == variable) expectedDomains[col] = domain
        }
    }

    fun valid(state: PropagationState, factorId: Int): Boolean {
        if (steps == null || !mark.precedes(state)) return false
        val unchanged = mark.holds(state) && !state.hasIntEventDirtyVars(factorId)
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
        mark.set(state)
        throw FinitePropagationInterrupted()
    }

    fun drop() {
        steps = null
    }

    override fun restore() = drop()
}
