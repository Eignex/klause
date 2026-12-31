package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.util.collections.cooperative.MutableIntObjectIndex
import com.eignex.util.collections.storage.primitiveCapacityBytes
import com.eignex.util.collections.storage.referenceCapacity

internal class IntEventOverflow {
    private val entries = MutableIntObjectIndex<IntEventPosting>()
    private var pending: MutableIntObjectIndex.Slot<IntEventPosting>? = null
    private var event = 0L
    private var position = 0
    private var sweeping = -1
    private var swept = 0
    private var deferredWork = 0L
    private var deferredScratch = 0L

    // Bitmask of IntEvent kinds that have at least one posting, so unsubscribed kinds skip hashing.
    var subscribedKinds = 0
        private set

    val size: Int get() = entries.size
    val primitiveCapacityBytes: Long get() = 40L + entries.primitiveCapacityBytes + size * 4L
    val referenceCapacity: Long get() = 2L + entries.referenceCapacity + size * 3L
    val lookupWork: Long get() = entries.lastWork

    operator fun get(key: Int): IntEventPosting? = entries[key]

    fun subscribe(key: Int, factor: Int): Long {
        subscribedKinds = subscribedKinds or (1 shl IntEvent.kindOf(key))
        val before = entries.size
        val posting = entries.getOrPut(key) { IntEventPosting() }
        return append(posting, before) { posting.add(factor) }
    }

    // An advised propagator subscribes with its advisor and the position of the term the event moves.
    fun subscribe(key: Int, factor: Int, advisor: IntEventAdvisor, term: Int): Long {
        subscribedKinds = subscribedKinds or (1 shl IntEvent.kindOf(key))
        val before = entries.size
        val posting = entries.getOrPut(key) { IntEventPosting() }
        val widening = if (posting.advisorCapacity == 0) posting.capacity * 3L + 2L else 0L
        return widening + append(posting, before) { posting.add(factor, advisor, term) }
    }

    private inline fun append(posting: IntEventPosting, previousSize: Int, add: () -> Unit): Long {
        val count = posting.size
        val columns = if (posting.advisorCapacity > 0) 3L else 1L
        val growth = if (count == posting.capacity) (count * 3L + 1L) * columns else 0L
        add()
        return entries.lastWork + (if (entries.size > previousSize) 4L else 0L) + 2L + growth
    }

    fun forEach(visit: (Long) -> Unit = {}, action: (Int, IntEventPosting) -> Unit) {
        entries.forEach(visit, action)
    }

    fun remap(remap: IntArray, base: Int): Pair<IntEventOverflow?, Long> {
        val replacement = IntEventOverflow()
        var work = 16L
        forEach({ work += it }) { key, posting ->
            var write = 0
            for (index in 0 until posting.size) {
                work += 3L
                val next = remappedFactor(posting.factor(index), remap, base)
                if (next >= 0) {
                    posting.keep(index, write++, next)
                    work += 2L
                }
            }
            posting.truncateTo(write)
            work++
            if (posting.capacity > write.coerceAtLeast(1)) work += write.coerceAtLeast(1) * 2L + 1L
            posting.trim()
            if (write > 0) {
                replacement.subscribedKinds = replacement.subscribedKinds or (1 shl IntEvent.kindOf(key))
                work += replacement.entries.put(key, posting)
            }
        }
        return replacement.takeUnless { it.size == 0 } to work
    }

    fun sweep(retired: Int, budget: ReclamationPreparation, isRetired: (Int) -> Boolean) {
        if (sweeping < 0) {
            if (swept == retired && (deferredWork == 0L || !budget.supports(deferredWork, deferredScratch))) return
            budget.fund(8L)
            sweeping = retired
            deferredWork = 0L
            deferredScratch = 0L
        }
        while (true) {
            val slot = pending ?: entries.firstAtOrAfter(event) { budget.visit(it) }?.also {
                budget.fund(2L)
                pending = it
                budget.advanced()
            }
            if (slot == null) {
                budget.fund(4L)
                swept = sweeping
                sweeping = -1
                event = 0L
                position = 0
                budget.advanced()
                return
            }
            val posting = slot.value
            if (position < posting.size) {
                budget.visit(4L)
                if (isRetired(posting.factor(position))) {
                    budget.fund(8L)
                    posting.removeAtSwap(position)
                } else position++
                budget.advanced()
            } else if (posting.size == 0) {
                check(entries.remove(slot, { budget.visit(it + 4L) }, { budget.visit(0L) }))
                advance(slot.key, budget)
            } else {
                finishPosting(slot.key, posting, budget)
            }
        }
    }

    private fun finishPosting(key: Int, posting: IntEventPosting, budget: ReclamationPreparation) {
        val count = posting.size.toLong()
        if (posting.capacity > count) {
            val columns = if (posting.advisorCapacity > 0) 3L else 1L
            val work = 7L + count * 2L * columns
            val scratch = count * Int.SIZE_BYTES * columns
            if (budget.supports(work, scratch)) {
                budget.fund(work, scratch)
                posting.trim()
            } else {
                val record = deferredWork == 0L || work < deferredWork
                budget.fund(if (record) 8L else 4L)
                if (record) {
                    deferredWork = work
                    deferredScratch = scratch
                }
            }
        } else {
            budget.fund(4L)
        }
        advance(key, budget)
    }

    private fun advance(key: Int, budget: ReclamationPreparation) {
        event = key.toLong() + 1L
        position = 0
        pending = null
        budget.advanced()
    }
}
