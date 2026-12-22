package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Every structure is empty when no factor opts in. Incremental states reserve
// slots for mid-life integer consumers. Clausal presolve has no integer events
// to deliver.
internal class IntEventMachinery private constructor(
    projection: PropagationProblem,
    incremental: Boolean,
    preparedOffsets: IntArray?,
    preparedFlat: IntArray?,
    preparedDirtyVars: ArrayList<IntArrayList?>?,
    preparedDirtyMark: ArrayList<IntHashSet?>?,
) {
    constructor(
        projection: PropagationProblem,
        incremental: Boolean,
    ) : this(projection, incremental, null, null, null, null)
    private val problem: Problem = projection.problem

    private val mutableIntEvents = incremental && !projection.clausalPresolve
    var on: Boolean = projection.usesIntEventWatchers || mutableIntEvents
        private set

    val deltaOn: Boolean = projection.usesIntEventDeltaConsumers || mutableIntEvents

    // Base subscriptions as a CSR built once: one list per `numIntVars * IntEvent.COUNT` slot would dominate
    // construction on a large model where most slots have no subscriber.
    internal val baseOffsets: IntArray
    internal val baseFlat: IntArray

    // Lazy: mid-life factors rarely subscribe (presolve appends Linear rows, which watch nothing).
    @Suppress("DoubleMutabilityForCollection") // null until the first mid-life subscription; assigned once, lazily
    internal var overflow: IntEventOverflow? = null

    init {
        if (preparedOffsets != null) {
            baseOffsets = preparedOffsets
            baseFlat = checkNotNull(preparedFlat)
        } else if (on) {
            val numSlots = problem.numIntVars * IntEvent.COUNT
            val offsets = IntArray(numSlots + 1)
            for (fid in 0 until problem.numFactors) {
                projection.enginePropagators[fid].initialIntEventWatches?.let {
                    for (packed in it) offsets[packed + 1]++
                }
            }
            for (s in 1..numSlots) offsets[s] += offsets[s - 1]
            val flat = IntArray(offsets[numSlots])
            val cursor = offsets.copyOf()
            for (fid in 0 until problem.numFactors) {
                projection.enginePropagators[fid].initialIntEventWatches?.let {
                    for (packed in it) {
                        flat[cursor[packed]++] =
                            fid
                    }
                }
            }
            baseOffsets = offsets
            baseFlat = flat
        } else {
            baseOffsets = emptyIntArray()
            baseFlat = emptyIntArray()
        }
    }

    // The base CSR is frozen, so later subscriptions go to the sparse `overflow`.
    fun subscribeMidlife(packed: Int, fid: Int): Long =
        subscribeOverflow { it.subscribe(packed, fid) }

    fun subscribeAdvised(packed: Int, fid: Int, advisor: IntEventAdvisor, term: Int): Long =
        subscribeOverflow { it.subscribe(packed, fid, advisor, term) }

    fun subscribeLearnedRow(packed: Int, fid: Int, row: LearnedIntegerPropagator, term: Int): Long =
        subscribeAdvised(packed, fid, row, term)

    private inline fun subscribeOverflow(subscribe: (IntEventOverflow) -> Long): Long {
        var work = 0L
        val index = overflow ?: IntEventOverflow().also {
            overflow = it
            work += 12L
        }
        return work + subscribe(index)
    }

    fun remapLearned(remap: IntArray, base: Int): Long {
        val previous = overflow ?: return 0L
        val (replacement, work) = previous.remap(remap, base)
        overflow = replacement
        return work
    }

    // [advise] receives each advised subscriber with the position of the term the event moves; [action] every other
    // subscriber.
    inline fun forEachWatcher(
        packed: Int,
        includeOverflow: Boolean,
        charge: (Long) -> Unit,
        advise: (Int, IntEventAdvisor, Int) -> Unit,
        action: (Int) -> Unit,
    ) {
        if (baseOffsets.isNotEmpty()) for (k in baseOffsets[packed] until baseOffsets[packed + 1]) action(baseFlat[k])
        if (!includeOverflow) return
        val index = overflow
        if (index == null || (index.subscribedKinds and (1 shl IntEvent.kindOf(packed))) == 0) return
        val posting = index[packed]
        charge(index.lookupWork)
        if (posting != null) {
            for (i in 0 until posting.size) {
                val row = posting.advisor(i)
                if (row == null) action(posting.factor(i)) else advise(posting.factor(i), row, posting.term(i))
            }
        }
    }

    // Kinds that occurred since the variable was last drained. Over-setting only over-wakes; under-setting drops
    // a wake. The driver marks and undoes only between propagation cycles, when every mask is clear, so no
    // stale bits survive a backtrack.
    var dirtyKinds: IntArray = if (on) IntArray(problem.numIntVars) else emptyIntArray()
        private set

    // A mid-life subscriber on a projection whose base factors watch no typed events. The base index stays empty, so
    // only overflow subscriptions dispatch.
    fun switchOn() {
        if (on) return
        on = true
        dirtyKinds = IntArray(problem.numIntVars)
    }

    // Per delta-consuming factor, the subscribed variables that fired since it last drained. Never cleared on
    // backtrack, so it is a superset of the real changes: a stale entry is harmless because the consumer diffs
    // its own reversible baseline, and no real change is missed. Grows with the factor store so a mid-life
    // consumer stays in bounds.
    val dirtyVars: ArrayList<IntArrayList?> =
        preparedDirtyVars ?: if (deltaOn) {
            ArrayList<IntArrayList?>(problem.numFactors).apply { repeat(problem.numFactors) { add(null) } }
        } else {
            ArrayList()
        }

    val dirtyMark: ArrayList<IntHashSet?> =
        preparedDirtyMark ?: if (deltaOn) {
            ArrayList<IntHashSet?>(problem.numFactors).apply { repeat(problem.numFactors) { add(null) } }
        } else {
            ArrayList()
        }
    companion object {
        fun preparation(projection: PropagationProblem): Sequence<IntEventMachinery?> = sequence {
            val problem = projection.problem
            val on = projection.usesIntEventWatchers
            val deltaOn = projection.usesIntEventDeltaConsumers
            val slots = if (on) problem.numIntVars * IntEvent.COUNT else 0
            val offsets = if (on) IntArray(slots + 1) else emptyIntArray()
            yield(null)
            var visits = 0
            if (on) {
                for (prop in projection.enginePropagators) {
                    prop.initialIntEventWatches?.let { watches ->
                        for (packed in watches) {
                            offsets[packed + 1]++
                            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                        }
                    }
                    if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                }
                for (slot in 1..slots) {
                    offsets[slot] += offsets[slot - 1]
                    if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                }
            }
            val flat = if (on) IntArray(offsets[slots]) else emptyIntArray()
            yield(null)
            val cursor = if (on) IntArray(offsets.size) else emptyIntArray()
            yield(null)
            for (slot in cursor.indices) {
                cursor[slot] = offsets[slot]
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            if (on) for (fid in projection.enginePropagators.indices) {
                projection.enginePropagators[fid].initialIntEventWatches?.let { watches ->
                    for (packed in watches) {
                        flat[cursor[packed]++] = fid
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                }
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val dirtyVars = ArrayList<IntArrayList?>(if (deltaOn) problem.numFactors else 0)
            yield(null)
            val dirtyMark = ArrayList<IntHashSet?>(if (deltaOn) problem.numFactors else 0)
            yield(null)
            if (deltaOn) repeat(problem.numFactors) {
                dirtyVars.add(null)
                dirtyMark.add(null)
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            yield(IntEventMachinery(projection, false, offsets, flat, dirtyVars, dirtyMark))
        }
    }
}
