package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.LocalSearchStepBatch
import kotlin.concurrent.Volatile
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

// Rows over one relation share the support index and one contiguous box that a sweep left unchanged.
@OptIn(ExperimentalAtomicApi::class)
internal class TableGroupCache(
    internal val arity: Int,
    internal val tuples: LongArray,
    internal val hi: LongArray?,
) {
    internal class Prepared(val index: ExtensionalSupportIndex?)

    @Volatile
    internal var prepared: Prepared? = null

    val isPrepared: Boolean get() = prepared != null

    fun preparedIndex(): ExtensionalSupportIndex? = checkNotNull(prepared).index

    fun supports(poll: () -> Unit): ExtensionalSupportIndex? = supportsWith {
        poll()
        true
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

    internal inline fun supportsWith(poll: () -> Boolean): ExtensionalSupportIndex? {
        prepared?.let { return it.index }
        val index = if (hi == null) ExtensionalSupportIndex.buildInline(tuples, arity, poll = poll) else null
        prepared?.let { return it.index }
        if (!poll()) return prepared?.index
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

    fun matchesNoop(domainAt: (Int) -> IntDomain): Boolean {
        val bounds = noop.load() ?: return false
        for (col in 0 until arity) {
            val d = domainAt(col)
            if (d.holeCount != 0L || d.min != bounds.mins[col] || d.max != bounds.maxs[col]) return false
        }
        return true
    }

    internal fun publishNoop(mins: LongArray, maxs: LongArray) {
        noop.compareAndSet(null, Bounds(mins.copyOf(), maxs.copyOf()))
    }

    inline fun recordIfUnchanged(
        mins: LongArray,
        maxs: LongArray,
        onStep: () -> Unit = {},
        domainAt: (Int) -> IntDomain,
    ) {
        if (hasNoop) return
        for (col in 0 until arity) {
            onStep()
            val domain = domainAt(col)
            if (domain.min != mins[col] || domain.max != maxs[col] || domain.holeCount != 0L) return
        }
        publishNoop(mins, maxs)
    }
}
