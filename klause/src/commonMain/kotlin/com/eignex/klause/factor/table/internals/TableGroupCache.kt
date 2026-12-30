package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.LocalSearchStepBatch
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.funded
import kotlin.concurrent.Volatile
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

// Rows over one relation share the support index and one contiguous box that a sweep left unchanged.
@OptIn(ExperimentalAtomicApi::class)
internal class TableGroupCache(private val arity: Int, private val tuples: LongArray, private val hi: LongArray?) {
    private class Prepared(val index: ExtensionalSupportIndex?)

    @Volatile
    private var prepared: Prepared? = null

    val isPrepared: Boolean get() = prepared != null

    fun preparedIndex(): ExtensionalSupportIndex? = checkNotNull(prepared).index

    fun supports(poll: () -> Unit): ExtensionalSupportIndex? {
        prepared?.let { return it.index }
        val index = if (hi == null) ExtensionalSupportIndex.build(tuples, arity, poll = poll) else null
        poll()
        prepared = Prepared(index)
        return index
    }

    suspend fun SequenceScope<Unit>.supportsSteps(batch: LocalSearchStepBatch): ExtensionalSupportIndex? {
        prepared?.let { return it.index }
        val index = if (hi == null) {
            ExtensionalSupportIndex.run {
                buildSteps(tuples, arity, batch) { prepared != null }
            }
        } else {
            null
        }
        prepared?.let { return it.index }
        if (batch.isFull()) yield(Unit)
        prepared = Prepared(index)
        return index
    }

    suspend fun SequenceScope<Boolean?>.supportsFunded(state: PropagationState): ExtensionalSupportIndex? {
        prepared?.let { return it.index }
        val index = if (hi == null) {
            ExtensionalSupportIndex.run {
                buildFunded(tuples, arity, state) { prepared != null }
            }
        } else {
            null
        }
        prepared?.let { return it.index }
        funded { state.checkFiniteWork() }
        prepared = Prepared(index)
        return index
    }

    // Racing sweeps can check different boxes. Publish both endpoints together and keep the first one.
    private class Bounds(val mins: LongArray, val maxs: LongArray)

    private val noop = AtomicReference<Bounds?>(null)

    val hasNoop: Boolean get() = noop.load() != null

    fun isNoop(mins: LongArray, maxs: LongArray): Boolean {
        val bounds = noop.load() ?: return false
        return bounds.mins.contentEquals(mins) && bounds.maxs.contentEquals(maxs)
    }

    fun matchesNoop(state: PropagationState, xs: IntArray): Boolean {
        val bounds = noop.load() ?: return false
        for (col in 0 until arity) {
            val d = state.intDomains[xs[col]]
            if (d.holeCount != 0L || d.min != bounds.mins[col] || d.max != bounds.maxs[col]) return false
        }
        return true
    }

    fun recordIfUnchanged(mins: LongArray, maxs: LongArray, domainAt: (Int) -> IntDomain) {
        if (noop.load() != null) return
        for (col in 0 until arity) {
            val domain = domainAt(col)
            if (domain.min != mins[col] || domain.max != maxs[col] || domain.holeCount != 0L) return
        }
        noop.compareAndSet(null, Bounds(mins.copyOf(), maxs.copyOf()))
    }

    suspend fun SequenceScope<Boolean?>.recordIfUnchangedFunded(
        mins: LongArray,
        maxs: LongArray,
        state: PropagationState,
        xs: IntArray,
    ) {
        if (noop.load() != null) return
        for (col in 0 until arity) {
            funded { state.checkFiniteWork() }
            val domain = state.intDomains[xs[col]]
            if (domain.min != mins[col] || domain.max != maxs[col] || domain.holeCount != 0L) return
        }
        noop.compareAndSet(null, Bounds(mins.copyOf(), maxs.copyOf()))
    }
}
