package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

// Every structure is empty when no factor opts in.
internal class IntEventMachinery private constructor(
    projection: PropagationProblem,
    private val base: BaseWatchers,
    // Per delta-consuming factor, the subscribed variables that fired since it last drained. Never cleared on
    // backtrack, so it is a superset of the real changes: a stale entry is harmless because the consumer diffs
    // its own reversible baseline, and no real change is missed.
    val dirtyVars: ArrayList<IntArrayList?>,
    val dirtyMark: ArrayList<IntHashSet?>,
) {
    private val problem: Problem = projection.problem

    var on: Boolean = projection.usesIntEventWatchers
        private set

    val deltaOn: Boolean = projection.usesIntEventDeltaConsumers

    @Suppress("DoubleMutabilityForCollection") // null until the first learned row subscribes
    internal var overflow: IntEventOverflow? = null

    // The base index is frozen, so later subscriptions go to the sparse `overflow`.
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
        base.forEach(packed, action)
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

    // A learned row on a projection whose base factors watch no typed events. The base index stays empty, so
    // only overflow subscriptions dispatch.
    fun switchOn() {
        if (on) return
        on = true
        dirtyKinds = IntArray(problem.numIntVars)
    }

    internal class BaseWatchers(
        private val offsets: IntArray,
        private val flat: IntArray,
        private val sparse: MutableIntObjectMap<IntArrayList>? = null,
    ) {
        inline fun forEach(packed: Int, action: (Int) -> Unit) {
            if (offsets.isNotEmpty()) {
                for (k in offsets[packed] until offsets[packed + 1]) action(flat[k])
            } else {
                val posting = sparse?.get(packed) ?: return
                for (i in 0 until posting.size) action(posting[i])
            }
        }
    }

    companion object {
        fun create(projection: PropagationProblem): IntEventMachinery =
            build(projection, staged = false, checkpoint = {}, visit = {})

        fun preparation(projection: PropagationProblem): Sequence<IntEventMachinery?> = sequence {
            var visits = 0
            val machinery = build(projection, staged = true, checkpoint = { yield(null) }) {
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            yield(machinery)
        }

        private inline fun build(
            projection: PropagationProblem,
            staged: Boolean,
            checkpoint: () -> Unit,
            visit: () -> Unit,
        ): IntEventMachinery {
            val problem = projection.problem
            val on = projection.usesIntEventWatchers
            val deltaOn = projection.usesIntEventDeltaConsumers
            val propagators = if (on) projection.enginePropagators else null
            val base = buildBase(problem.numIntVars, propagators, staged, checkpoint, visit)
            val dirtyVars = ArrayList<IntArrayList?>(if (deltaOn) problem.numFactors else 0)
            checkpoint()
            val dirtyMark = ArrayList<IntHashSet?>(if (deltaOn) problem.numFactors else 0)
            checkpoint()
            if (deltaOn) repeat(problem.numFactors) {
                dirtyVars.add(null)
                dirtyMark.add(null)
                visit()
            }
            return IntEventMachinery(projection, base, dirtyVars, dirtyMark)
        }

        internal inline fun buildBase(
            numIntVars: Int,
            propagators: Array<out Propagator>?,
            staged: Boolean,
            checkpoint: () -> Unit,
            visit: () -> Unit,
        ): BaseWatchers {
            // The CSR needs a trailing offset even when the last packed event still fits in an Int.
            if (propagators != null && numIntVars > (Int.MAX_VALUE - 1) / IntEvent.COUNT) {
                val sparse = MutableIntObjectMap<IntArrayList>()
                checkpoint()
                for (fid in propagators.indices) {
                    propagators[fid].initialIntEventWatches?.let { watches ->
                        for (packed in watches) {
                            sparse.getOrPut(packed) { IntArrayList(1) }.add(fid)
                            visit()
                        }
                    }
                    visit()
                }
                return BaseWatchers(emptyIntArray(), emptyIntArray(), sparse)
            }
            val on = propagators != null
            val slots = if (on) numIntVars * IntEvent.COUNT else 0
            val offsets = if (on) IntArray(slots + 1) else emptyIntArray()
            checkpoint()
            if (propagators != null) {
                for (prop in propagators) {
                    prop.initialIntEventWatches?.let { watches ->
                        for (packed in watches) {
                            offsets[packed + 1]++
                            visit()
                        }
                    }
                    visit()
                }
                for (slot in 1..slots) {
                    offsets[slot] += offsets[slot - 1]
                    visit()
                }
            }
            val flat = if (on) IntArray(offsets[slots]) else emptyIntArray()
            checkpoint()
            val cursor = when {
                !on -> emptyIntArray()
                staged -> IntArray(offsets.size)
                else -> offsets.copyOf()
            }
            checkpoint()
            if (staged) for (slot in cursor.indices) {
                cursor[slot] = offsets[slot]
                visit()
            }
            if (propagators != null) for (fid in propagators.indices) {
                propagators[fid].initialIntEventWatches?.let { watches ->
                    for (packed in watches) {
                        flat[cursor[packed]++] = fid
                        visit()
                    }
                }
                visit()
            }
            return BaseWatchers(offsets, flat)
        }
    }
}
