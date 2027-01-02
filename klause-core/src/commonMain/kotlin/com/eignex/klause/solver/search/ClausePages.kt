package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.emptyIntArray

// Zero-allocation view over a contiguous literal range, backed by a clause page slab or a literal array.
@InternalKlauseApi
class ClauseLiteralSlice(
    var data: IntArray = emptyIntArray(),
    var start: Int = 0,
    var end: Int = 0,
    var excludedVar: Int = -1,
) {
    // Always true, so a provider of slices can end with it.
    fun cover(literals: IntArray, from: Int = 0, to: Int = literals.size, excludedVar: Int = -1): Boolean {
        data = literals
        start = from
        end = to
        this.excludedVar = excludedVar
        return true
    }
}

// The literals of learned clauses, by clause id. Each 64-row page packs its clauses' literals into one flat IntArray
// slab so unit propagation and conflict analysis avoid per-clause heap objects, and a page goes with its last clause.
@InternalKlauseApi
class ClausePages(
    private val trackScan: Boolean = false,
    private val stagedPageGrowth: Boolean = false,
) {
    @InternalKlauseApi
    class Page(
        capacity: Int,
        initialSlabCapacity: Int,
        private val trackScan: Boolean = false,
        private val stagedGrowth: Boolean = false,
    ) {
        var offsets = IntArray(capacity)
        var lengths = IntArray(capacity)
        var scan = if (trackScan) IntArray(capacity) else emptyIntArray()
        var slab = IntArray(initialSlabCapacity)
        var slabUsed = 0
        var liveLiterals = 0
        var live = 0

        fun metaGrowthWork(required: Int): Long {
            if (required <= lengths.size) return 0L
            val metaFactor = if (trackScan) 6L else 4L
            val metaCopy = if (trackScan) 3L else 2L
            return clausePageCapacity(stagedGrowth, required) * metaFactor + lengths.size * metaCopy + 4L
        }

        fun growthWork(required: Int, addedLiterals: Int): Long {
            var work = metaGrowthWork(required)
            val cap = growthCapacity(addedLiterals)
            if (cap != 0) {
                work += cap * 2L + liveLiterals + 4L
                if (liveLiterals != slabUsed) work += lengths.size
            }
            return work
        }

        fun growTo(required: Int) {
            if (required > lengths.size) {
                val cap = clausePageCapacity(stagedGrowth, required)
                offsets = offsets.copyOf(cap)
                lengths = lengths.copyOf(cap)
                if (trackScan) scan = scan.copyOf(cap)
            }
        }

        private fun growthCapacity(addedLiterals: Int): Int {
            if (addedLiterals <= slab.size - slabUsed) return 0
            // A fragmented page needs only the live spans after repacking.
            require(addedLiterals <= Int.MAX_VALUE - liveLiterals) { "clause page exceeds the slab index range" }
            val current = if (liveLiterals == slabUsed) slab.size else 0
            return slabCapacityFor(current, liveLiterals + addedLiterals)
        }

        private fun ensureSlab(addedLiterals: Int) {
            val cap = growthCapacity(addedLiterals)
            if (cap == 0) return
            if (liveLiterals == slabUsed) slab = slab.copyOf(cap) else repack(cap)
        }

        // The capacity a sparse slab shrinks to, or 0 when its live literals fill enough of it.
        private fun compactedCapacity(): Int {
            val sparse = live != 0 && slab.size > CLAUSE_PAGE_MIN_SLAB_CAPACITY &&
                liveLiterals.toLong() * CLAUSE_PAGE_COMPACT_DIVISOR < slab.size.toLong()
            return if (sparse) maxOf(liveLiterals, CLAUSE_PAGE_MIN_SLAB_CAPACITY) else 0
        }

        fun compactSlabIfSparse(): Long {
            val capacity = compactedCapacity()
            return if (capacity == 0) 0L else repack(capacity)
        }

        // Leaves a page that would take more than half a window alone, so a window that also reduces the store
        // still finishes.
        fun compactSlabIfSparse(budget: ReclamationPreparation) {
            val capacity = compactedCapacity()
            if (capacity == 0) return
            val work = capacity * 2L + liveLiterals + 4L
            val scratch = capacity.toLong() * Int.SIZE_BYTES
            if (!budget.supports(work * 2L, scratch)) return
            budget.fund(work, scratch)
            repack(capacity)
        }

        // Copies the live spans to the front of a new slab of [capacity].
        private fun repack(capacity: Int): Long {
            val nextSlab = IntArray(capacity)
            var dst = 0
            for (slotIdx in lengths.indices) {
                val len = lengths[slotIdx]
                if (len == 0) continue
                val src = offsets[slotIdx]
                slab.copyInto(nextSlab, destinationOffset = dst, startIndex = src, endIndex = src + len)
                offsets[slotIdx] = dst
                dst += len
            }
            slab = nextSlab
            slabUsed = dst
            return capacity * 2L + dst + 4L
        }

        fun append(slot: Int, source: IntArray, from: Int, to: Int, slabReserve: Int = to - from) {
            ensureSlab(slabReserve)
            if (slot >= lengths.size) growTo(slot + 1)
            source.copyInto(slab, destinationOffset = slabUsed, startIndex = from, endIndex = to)
            offsets[slot] = slabUsed
            lengths[slot] = to - from
            if (trackScan) scan[slot] = 2
            slabUsed += to - from
            liveLiterals += to - from
            live++
        }
    }

    private var pages: Array<Page?> = arrayOfNulls(1)
    var size = 0
        private set

    fun pageOrNull(index: Int): Page? {
        val table = pages
        val page = index ushr PAGE_SHIFT
        return if (page < table.size) table[page] else null
    }

    fun pageFor(index: Int): Page = checkNotNull(pageOrNull(index))

    private fun isStaged(pageIndex: Int): Boolean = stagedPageGrowth && pageIndex > 0

    private fun tableCapacityFor(page: Int): Int =
        if (page < pages.size) pages.size else maxOf(page + 1, pages.size * 2)

    private fun install(index: Int, page: Page) {
        val capacity = tableCapacityFor(index)
        if (capacity > pages.size) pages = pages.copyOf(capacity)
        pages[index] = page
    }

    fun admissionWork(literals: Int): Long = admissionWorkAt(size, literals)

    fun admissionWorkAt(targetIndex: Int, literals: Int): Long {
        val required = (targetIndex and PAGE_MASK) + 1
        val pageIndex = targetIndex ushr PAGE_SHIFT
        val tableCapacity = tableCapacityFor(pageIndex)
        val growth = if (tableCapacity > pages.size) tableCapacity * 2L else 0L
        val metaFactor = if (trackScan) 6L else 4L
        val allocation = pageOrNull(targetIndex)?.growthWork(required, literals)
            ?: (clausePageCapacity(isStaged(pageIndex), required) * metaFactor + slabCapacityFor(0, literals) * 2L + 8L)
        return literals * 2L + 12L + growth + allocation
    }

    fun add(literals: IntArray) = addAt(size, literals)

    fun addAt(targetIndex: Int, literals: IntArray) {
        val slot = targetIndex and PAGE_MASK
        val pageIndex = targetIndex ushr PAGE_SHIFT
        val staged = isStaged(pageIndex)
        val page = pageOrNull(targetIndex)
            ?: Page(
                clausePageCapacity(staged, slot + 1),
                slabCapacityFor(0, literals.size),
                trackScan,
                stagedGrowth = staged,
            ).also {
                install(pageIndex, it)
            }
        page.append(slot, literals, 0, literals.size)
        if (targetIndex >= size) size = targetIndex + 1
    }

    operator fun get(index: Int): IntArray {
        val page = pageFor(index)
        val slot = index and PAGE_MASK
        val len = page.lengths[slot]
        check(len > 0) { "released or absent payload at index $index" }
        val start = page.offsets[slot]
        return page.slab.copyOfRange(start, start + len)
    }

    fun literalAt(index: Int, k: Int): Int {
        val page = pageFor(index)
        val slot = index and PAGE_MASK
        return page.slab[page.offsets[slot] + k]
    }

    fun length(index: Int): Int {
        val page = pageOrNull(index) ?: return 0
        val slot = index and PAGE_MASK
        return if (slot < page.lengths.size) page.lengths[slot] else 0
    }

    fun fillSlice(index: Int, out: ClauseLiteralSlice, excludedVar: Int = -1): Boolean {
        if (index !in 0 until size) return false
        val page = pageOrNull(index) ?: return false
        val slot = index and PAGE_MASK
        val len = if (slot < page.lengths.size) page.lengths[slot] else 0
        if (len == 0) return false
        val start = page.offsets[slot]
        return out.cover(page.slab, start, start + len, excludedVar)
    }

    inline fun withClause(index: Int, action: (slab: IntArray, start: Int, length: Int) -> Unit) {
        val page = pageFor(index)
        val slot = index and PAGE_MASK
        action(page.slab, page.offsets[slot], page.lengths[slot])
    }

    inline fun withLiveClause(index: Int, action: (slab: IntArray, start: Int, length: Int) -> Unit): Boolean {
        val page = pageOrNull(index) ?: return false
        val slot = index and PAGE_MASK
        val len = if (slot < page.lengths.size) page.lengths[slot] else 0
        if (len == 0) return false
        action(page.slab, page.offsets[slot], len)
        return true
    }

    inline fun compactRemap(
        remap: IntArray,
        newCount: Int,
        charge: (Long) -> Unit,
        plannedPageLiterals: IntArray = emptyIntArray(),
        onMove: (from: Int, to: Int) -> Unit = { _, _ -> },
    ) {
        val n = remap.size
        for (i in 0 until n) {
            charge(1L)
            if (remap[i] < 0) release(i)
        }
        for (i in 0 until n) {
            val target = remap[i]
            if (target >= 0) {
                onMove(i, target)
                charge(move(i, target, plannedPageLiterals.getOrElse(target ushr PAGE_SHIFT) { 0 }))
            }
        }
        charge(trimTo(newCount))
    }

    fun release(index: Int) {
        val page = pageOrNull(index) ?: return
        val slot = index and PAGE_MASK
        if (slot >= page.lengths.size) return
        val len = page.lengths[slot]
        if (len == 0) return
        page.lengths[slot] = 0
        page.liveLiterals -= len
        page.live--
        if (page.live == 0) pages[index ushr PAGE_SHIFT] = null
    }

    fun move(source: Int, target: Int, plannedTargetLiterals: Int = 0): Long {
        if (source == target) return 1L
        var work = 32L
        val sourceIndex = source ushr PAGE_SHIFT
        val sourcePage = pageOrNull(source) ?: return work
        val sourceSlot = source and PAGE_MASK
        val len = if (sourceSlot < sourcePage.lengths.size) sourcePage.lengths[sourceSlot] else 0
        if (len == 0) return work
        val srcStart = sourcePage.offsets[sourceSlot]
        val targetIndex = target ushr PAGE_SHIFT
        val targetSlot = target and PAGE_MASK
        if (sourceIndex == targetIndex) {
            if (targetSlot >= sourcePage.lengths.size) {
                work += sourcePage.metaGrowthWork(targetSlot + 1)
                sourcePage.growTo(targetSlot + 1)
            }
            check(sourcePage.lengths[targetSlot] == 0)
            sourcePage.offsets[targetSlot] = srcStart
            sourcePage.lengths[targetSlot] = len
            if (trackScan) sourcePage.scan[targetSlot] = sourcePage.scan[sourceSlot]
            sourcePage.lengths[sourceSlot] = 0
            return work
        }
        val staged = isStaged(targetIndex)
        val targetPage = pageOrNull(target)
            ?: Page(
                clausePageCapacity(staged, targetSlot + 1),
                slabCapacityFor(0, maxOf(len, plannedTargetLiterals)),
                trackScan,
                stagedGrowth = staged,
            ).also {
                install(targetIndex, it)
                work += it.lengths.size * (if (trackScan) 6L else 4L) + it.slab.size * 2L + 8L
            }
        val slabReserve = if (plannedTargetLiterals > targetPage.liveLiterals) {
            maxOf(len, plannedTargetLiterals - targetPage.liveLiterals)
        } else len
        work += targetPage.growthWork(targetSlot + 1, slabReserve)
        check(targetSlot >= targetPage.lengths.size || targetPage.lengths[targetSlot] == 0)
        targetPage.append(targetSlot, sourcePage.slab, srcStart, srcStart + len, slabReserve)
        if (trackScan) targetPage.scan[targetSlot] = sourcePage.scan[sourceSlot]
        sourcePage.lengths[sourceSlot] = 0
        sourcePage.liveLiterals -= len
        sourcePage.live--
        if (sourcePage.live == 0) pages[sourceIndex] = null
        return work + len
    }

    fun trimTo(count: Int): Long {
        size = count
        var work = 1L
        val pageCount = if (count == 0) 0 else ((count - 1) ushr PAGE_SHIFT) + 1
        if (pages.size > maxOf(pageCount, 1) * 2) {
            pages = pages.copyOf(maxOf(pageCount, 1))
            work += pages.size * 2L
        }
        for (page in pages) if (page != null) work += page.compactSlabIfSparse()
        if (count > 0) {
            val page = pageOrNull(count - 1)
            val required = ((count - 1) and PAGE_MASK) + 1
            if (page != null && page.lengths.size > required) {
                page.offsets = page.offsets.copyOf(required)
                page.lengths = page.lengths.copyOf(required)
                if (trackScan) page.scan = page.scan.copyOf(required)
                work += required * (if (trackScan) 6L else 4L) + 4L
            }
        }
        return work
    }

    fun prepareRemap(budget: ReclamationPreparation) {
        val count = ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).coerceAtLeast(1L)
        budget.atomic(
            size * 8L + pages.size * 2L + count * PAGE_SIZE * 2L,
            count * (PAGE_SIZE * Long.SIZE_BYTES * 2L + 128L),
        )
    }

    // Reserves literal-copy, destination-slab growth, and sparse-slab compaction costs for the actual surviving
    // rows before the irreversible compaction remap begins, returning per-destination-page literal totals for pages
    // that receive cross-page moves so each destination slab sizes once.
    fun prepareRetainedRemap(budget: ReclamationPreparation, retained: BooleanArray): IntArray {
        val limit = minOf(size, retained.size)
        var survivors = 0
        var curSrcPageIdx = -1
        var curSrcPage: Page? = null
        var curDstPageIdx = -1
        var dstStayLits = 0L
        var dstMovedLits = 0L
        var planned = emptyIntArray()
        for (i in 0 until limit) {
            budget.visit()
            if (!retained[i]) continue
            val srcPageIdx = i ushr PAGE_SHIFT
            if (srcPageIdx != curSrcPageIdx) {
                curSrcPageIdx = srcPageIdx
                curSrcPage = pageOrNull(i)
            }
            val srcSlot = i and PAGE_MASK
            val page = curSrcPage
            val len = if (page != null && srcSlot < page.lengths.size) page.lengths[srcSlot] else 0
            val dstPageIdx = (survivors++) ushr PAGE_SHIFT
            if (dstPageIdx != curDstPageIdx) {
                if (curDstPageIdx >= 0) {
                    planned = reserveDestinationPage(budget, curDstPageIdx, dstStayLits, dstMovedLits, planned)
                }
                curDstPageIdx = dstPageIdx
                dstStayLits = 0L
                dstMovedLits = 0L
            }
            if (srcPageIdx == dstPageIdx) dstStayLits += len else dstMovedLits += len
        }
        if (curDstPageIdx >= 0) {
            planned = reserveDestinationPage(budget, curDstPageIdx, dstStayLits, dstMovedLits, planned)
        }
        return planned
    }

    private fun reserveDestinationPage(
        budget: ReclamationPreparation,
        dstPageIdx: Int,
        stayLits: Long,
        movedLits: Long,
        planned: IntArray,
    ): IntArray {
        val totalLits = stayLits + movedLits
        if (totalLits == 0L) return planned
        if (totalLits > Int.MAX_VALUE) throw ReclamationPreparation.Deferred
        if (movedLits == 0L) {
            val dstPage = pages[dstPageIdx] ?: return planned
            if (dstPage.slab.size <= CLAUSE_PAGE_MIN_SLAB_CAPACITY ||
                totalLits * CLAUSE_PAGE_COMPACT_DIVISOR >= dstPage.slab.size.toLong()
            ) {
                return planned
            }
            val tightCap = maxOf(totalLits, CLAUSE_PAGE_MIN_SLAB_CAPACITY.toLong())
            val work = tightCap * 2L + totalLits + 4L
            val atomicUnits = (work + RECLAMATION_ATOMIC_PRICE - 1L) / RECLAMATION_ATOMIC_PRICE
            budget.atomic(atomicUnits, tightCap * Int.SIZE_BYTES)
            return planned
        }
        val cap = slabCapacityFor(0, totalLits.toInt()).toLong()
        // Beyond the last doubling, each incoming row can require another exact-size allocation and copy.
        val extra = if (totalLits > (1L shl (Int.SIZE_BITS - 2))) totalLits * PAGE_SIZE else 0L
        val work = movedLits + cap * 12L + PAGE_SIZE + extra * 3L
        val atomicUnits = (work + RECLAMATION_ATOMIC_PRICE - 1L) / RECLAMATION_ATOMIC_PRICE
        budget.atomic(atomicUnits, (cap * 2L + extra) * Int.SIZE_BYTES)
        val out = if (planned.isEmpty()) {
            val maxDstPages = (size + PAGE_MASK) ushr PAGE_SHIFT
            budget.visit(maxDstPages.toLong(), maxDstPages.toLong() * Int.SIZE_BYTES)
            IntArray(maxDstPages)
        } else planned
        out[dstPageIdx] = totalLits.toInt()
        return out
    }

    @InternalKlauseApi
    companion object {
        const val PAGE_SHIFT = 6
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1

        fun slabCapacityFor(current: Int, needed: Int): Int {
            var cap = maxOf(current, CLAUSE_PAGE_MIN_SLAB_CAPACITY)
            while (cap < needed) {
                if (cap > Int.MAX_VALUE / 2) return needed
                cap *= 2
            }
            return cap
        }
    }
}

internal fun pageCapacityFor(rows: Int): Int = 1 shl (Int.SIZE_BITS - (rows - 1).countLeadingZeroBits())

private fun clausePageCapacity(staged: Boolean, required: Int): Int = when {
    !staged -> pageCapacityFor(required)
    required <= CLAUSE_PAGE_STAGED_INITIAL_ROWS -> CLAUSE_PAGE_STAGED_INITIAL_ROWS
    else -> ClausePages.PAGE_SIZE
}
