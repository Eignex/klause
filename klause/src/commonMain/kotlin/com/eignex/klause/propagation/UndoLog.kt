package com.eignex.klause.propagation

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// Column-wise undo journal: each record captures a cell's prior value, so a pop costs O(changes since the mark)
// rather than a snapshot's O(numVars). Tags: 0 bool pin (prior is always unassigned; int columns are padding),
// 1 int change (the full prior int-var state), 2 interior carve (just the carved value). Atom slots have their own
// trail in [AtomStore].
internal class UndoLog(pagedBool: Boolean = false) {
    private val boolEntries = if (pagedBool) BooleanUndoEntries() else null
    private val tags = if (pagedBool) null else IntArrayList()
    private val variableIds = if (pagedBool) null else IntArrayList()
    val level = IntArrayList() // int: prior intLevel
    val minLvl = IntArrayList() // int: prior intMinLevel
    val maxLvl = IntArrayList() // int: prior intMaxLevel
    val minReason = IntArrayList() // int: prior intMinReason
    val maxReason = IntArrayList() // int: prior intMaxReason
    val carved = LongArrayList() // long: carved value (tag 2); padding otherwise
    val domain = ArrayList<IntDomain?>() // int: prior intDomains[v]
    val minAnt = ArrayList<IntArray?>() // int: prior intMinAntecedents
    val maxAnt = ArrayList<IntArray?>() // int: prior intMaxAntecedents
    val holeHistLen = IntArrayList() // int: prior holeHist length for the var

    // Kept apart from the domain columns so the hot mutation path pays nothing; each cell holds its own typed
    // prior-value stack, so restore is box-free.
    val revTrail = ArrayList<Trailed>()

    val size: Int get() = boolEntries?.size ?: checkNotNull(tags).size

    fun add(tag: Int, variable: Int) {
        val entries = boolEntries
        if (entries == null) {
            checkNotNull(tags).add(tag)
            checkNotNull(variableIds).add(variable)
        } else {
            check(tag == 0)
            entries.add(variable)
        }
    }

    fun tagAt(index: Int): Int {
        tags?.let { return it[index] }
        checkNotNull(boolEntries).checkIndex(index)
        return 0
    }

    fun variableAt(index: Int): Int = boolEntries?.get(index) ?: checkNotNull(variableIds)[index]

    fun observeEntryMemory(sample: SharingMemoryObservation): Long {
        boolEntries?.let { return it.observeMemory(sample) }
        var bytes = 0L
        for (column in arrayOf(checkNotNull(tags), checkNotNull(variableIds))) {
            sample.step()
            val backing = column.borrowBackingArray()
            val capacity = backing.size.toLong() * Int.SIZE_BYTES
            sample.owned(backing, capacity, true)
            bytes += capacity
        }
        return bytes
    }

    fun truncateTo(n: Int) {
        boolEntries?.truncateTo(n)
        tags?.truncateTo(n)
        variableIds?.truncateTo(n)
        level.truncateTo(n)
        minLvl.truncateTo(n)
        maxLvl.truncateTo(n)
        minReason.truncateTo(n)
        maxReason.truncateTo(n)
        carved.truncateTo(n)
        while (domain.size > n) domain.removeAt(domain.size - 1)
        while (minAnt.size > n) minAnt.removeAt(minAnt.size - 1)
        while (maxAnt.size > n) maxAnt.removeAt(maxAnt.size - 1)
        holeHistLen.truncateTo(n)
    }
}

private class BooleanUndoEntries {
    private var pages = emptyArray<IntArray?>()
    var size = 0
        private set

    fun add(variable: Int) {
        val pageIndex = size ushr PAGE_SHIFT
        val offset = size and PAGE_MASK
        if (pageIndex == pages.size) pages = pages.copyOf(maxOf(1, pages.size * 2))
        var page = pages[pageIndex]
        if (page == null) {
            page = IntArray(if (pageIndex == 0) 8 else PAGE_SIZE)
            pages[pageIndex] = page
        } else if (offset == page.size) {
            // Small journals can grow their first page without copying a long live prefix.
            page = page.copyOf(page.size * 2)
            pages[pageIndex] = page
        }
        page[offset] = variable
        size++
    }

    fun checkIndex(index: Int) {
        if (index !in 0 until size) throw IndexOutOfBoundsException("Index $index, size $size")
    }

    operator fun get(index: Int): Int {
        checkIndex(index)
        return checkNotNull(pages[index ushr PAGE_SHIFT])[index and PAGE_MASK]
    }

    fun truncateTo(count: Int) {
        require(count >= 0)
        // Retaining the pages across decisions lets the next append reuse them after replay truncates the prefix.
        size = minOf(size, count)
    }

    fun observeMemory(sample: SharingMemoryObservation): Long {
        sample.ownedReferences(pages, pages.size.toLong(), true)
        var bytes = 0L
        for (page in pages) {
            sample.step()
            if (page == null) break
            val capacity = page.size.toLong() * Int.SIZE_BYTES
            sample.owned(page, capacity, true)
            bytes += capacity
        }
        return bytes
    }

    private companion object {
        const val PAGE_SHIFT = 10
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
