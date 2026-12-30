package com.eignex.klause.propagation

import com.eignex.klause.solver.search.RECLAMATION_ATOMIC_PRICE
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.util.MutableIntObjectIndex
import com.eignex.util.arrays.emptyIntArray

// Contiguous per-page slab storage for learned clauses. Each 64-row page packs its clauses' literals into one
// flat IntArray slab so BCP and conflict analysis avoid per-clause heap objects while retaining independent
// page release and bounded directory cleanup.
internal class NativeLearnedPayloads(
    private val state: PropagationState? = null,
    private val trackScan: Boolean = false,
) {
    internal class Page(capacity: Int, initialSlabCapacity: Int, private val trackScan: Boolean = false) :
        DirectoryPage<Page>() {
        var offsets = IntArray(capacity)
        var lengths = IntArray(capacity)
        var scan = if (trackScan) IntArray(capacity) else emptyIntArray()
        var slab = IntArray(initialSlabCapacity)
        var slabUsed = 0
        var liveLiterals = 0
        var live = 0
        override val occupied: Boolean get() = live != 0

        fun growthWork(required: Int, addedLiterals: Int): Long {
            var work = 0L
            val metaFactor = if (trackScan) 6L else 4L
            val metaCopy = if (trackScan) 3L else 2L
            if (required > lengths.size) work += pageCapacityFor(required) * metaFactor + lengths.size * metaCopy + 4L
            val cap = growthCapacity(addedLiterals)
            if (cap != 0) {
                work += cap * 2L + liveLiterals + 4L
                if (liveLiterals != slabUsed) work += lengths.size
            }
            return work
        }

        fun growTo(required: Int) {
            if (required > lengths.size) {
                val cap = pageCapacityFor(required)
                offsets = offsets.copyOf(cap)
                lengths = lengths.copyOf(cap)
                if (trackScan) scan = scan.copyOf(cap)
            }
        }

        private fun growthCapacity(addedLiterals: Int): Int {
            if (addedLiterals <= slab.size - slabUsed) return 0
            // A fragmented page needs only the live spans after repacking.
            require(addedLiterals <= Int.MAX_VALUE - liveLiterals) { "Learned payload exceeds the slab index range" }
            val current = if (liveLiterals == slabUsed) slab.size else 0
            return slabCapacityFor(current, liveLiterals + addedLiterals)
        }

        private fun ensureSlab(addedLiterals: Int) {
            val cap = growthCapacity(addedLiterals)
            if (cap == 0) return
            if (liveLiterals == slabUsed) slab = slab.copyOf(cap) else repack(cap)
        }

        fun compactSlabIfSparse(): Long {
            if (live == 0) return 0L
            if (slab.size <= NATIVE_PAYLOAD_MIN_SLAB_CAPACITY ||
                liveLiterals.toLong() * NATIVE_PAYLOAD_SLAB_COMPACT_DIVISOR >= slab.size.toLong()
            ) {
                return 0L
            }
            return repack(maxOf(liveLiterals, NATIVE_PAYLOAD_MIN_SLAB_CAPACITY))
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

        fun append(slot: Int, source: IntArray, from: Int, to: Int) {
            ensureSlab(to - from)
            growTo(slot + 1)
            source.copyInto(slab, destinationOffset = slabUsed, startIndex = from, endIndex = to)
            offsets[slot] = slabUsed
            lengths[slot] = to - from
            if (trackScan) scan[slot] = 2
            slabUsed += to - from
            liveLiterals += to - from
            live++
        }
    }

    private class PageCache {
        val indices = IntArray(NATIVE_PAYLOAD_CACHE_SIZE)
        val pages = arrayOfNulls<Page>(NATIVE_PAYLOAD_CACHE_SIZE)
    }

    private val directory = MutableIntObjectIndex<Page>()
    private var primary: Page? = null
    private var cache: PageCache? = null
    private val emptied = EmptyPages(::unlink)
    private var budget: ReclamationPreparation? = null
    var size = 0
        private set

    // Reserve both arrays at preparation even when no lookup goes beyond the primary page.
    val preparationWork: Long get() = 46L + NATIVE_PAYLOAD_CACHE_SIZE * 4L

    private fun pageCache(): PageCache = cache ?: PageCache().also { cache = it }

    fun <T> usingBudget(active: ReclamationPreparation, operation: () -> T): T {
        val previous = budget
        budget = active
        return try {
            operation()
        } finally {
            budget = previous
        }
    }

    private inline fun locate(index: Int, visit: (Long) -> Unit): Page? {
        if (index == 0) return primary
        val table = pageCache()
        val cacheSlot = index and CACHE_MASK
        if (table.indices[cacheSlot] == index) return table.pages[cacheSlot]
        val page = directory.lookup(index, visit)
        table.indices[cacheSlot] = index
        table.pages[cacheSlot] = page
        return page
    }

    private fun pageAt(index: Int): Page? {
        if (index == 0) return primary
        val table = pageCache()
        val cacheSlot = index and CACHE_MASK
        if (table.indices[cacheSlot] == index) return table.pages[cacheSlot]
        return locate(index) { units ->
            val active = budget
            if (active != null) active.visit(units) else state?.let { it.work += units }
        }
    }

    fun pageFor(index: Int): Page = checkNotNull(pageAt(index ushr PAGE_SHIFT))

    fun pageOrNull(index: Int): Page? = pageAt(index ushr PAGE_SHIFT)

    fun admissionWork(literals: Int): Long = admissionWorkAt(size, literals)

    fun admissionWorkAt(targetIndex: Int, literals: Int): Long {
        val index = targetIndex ushr PAGE_SHIFT
        val required = (targetIndex and PAGE_MASK) + 1
        var lookup = 0L
        val page = locate(index) { lookup += it }
        val insertion = if (page != null || index == 0) 0L else directory.insertionWork(index)
        val metaFactor = if (trackScan) 6L else 4L
        val allocation = page?.growthWork(required, literals)
            ?: (pageCapacityFor(required) * metaFactor + slabCapacityFor(0, literals) * 2L + 8L)
        return literals * 2L + (if (index == 0) 12L else 14L) + lookup + insertion + allocation
    }

    fun add(literals: IntArray) = addAt(size, literals)

    fun addAt(targetIndex: Int, literals: IntArray) {
        val index = targetIndex ushr PAGE_SHIFT
        val slot = targetIndex and PAGE_MASK
        val page = pageAt(index) ?: Page(pageCapacityFor(slot + 1), slabCapacityFor(0, literals.size), trackScan).also {
            install(index, it) {}
        }
        page.append(slot, literals, 0, literals.size)
        if (targetIndex >= size) size = targetIndex + 1
    }

    private fun install(index: Int, page: Page, insertionWork: (Long) -> Unit) {
        if (index == 0) primary = page else {
            page.slot = directory.getOrPutSlot(index) { page }
            insertionWork(directory.lastWork)
            val table = pageCache()
            val cacheSlot = index and CACHE_MASK
            table.indices[cacheSlot] = index
            table.pages[cacheSlot] = page
        }
    }

    operator fun get(index: Int): IntArray {
        val page = checkNotNull(pageAt(index ushr PAGE_SHIFT))
        val slot = index and PAGE_MASK
        val len = page.lengths[slot]
        check(len > 0) { "released or absent payload at index $index" }
        val start = page.offsets[slot]
        return page.slab.copyOfRange(start, start + len)
    }

    fun literalAt(index: Int, k: Int): Int {
        val page = checkNotNull(pageAt(index ushr PAGE_SHIFT))
        val slot = index and PAGE_MASK
        return page.slab[page.offsets[slot] + k]
    }

    fun length(index: Int): Int {
        val page = pageAt(index ushr PAGE_SHIFT) ?: return 0
        val slot = index and PAGE_MASK
        return if (slot < page.lengths.size) page.lengths[slot] else 0
    }

    fun release(index: Int) {
        val page = pageAt(index ushr PAGE_SHIFT) ?: return
        val slot = index and PAGE_MASK
        if (slot >= page.lengths.size) return
        val len = page.lengths[slot]
        if (len == 0) return
        page.lengths[slot] = 0
        page.liveLiterals -= len
        page.live--
        if (page.live == 0) empty(page)
    }

    private fun empty(page: Page) {
        page.offsets = emptyIntArray()
        page.lengths = emptyIntArray()
        page.scan = emptyIntArray()
        page.slab = emptyIntArray()
        page.slabUsed = 0
        page.liveLiterals = 0
        emptied.add(page)
    }

    fun sweepDirectory(budget: ReclamationPreparation) = emptied.drain({
        budget.fund(it)
    }, budget::advanced)

    private fun unlink(page: Page) {
        val slot = page.slot
        if (slot == null) {
            check(primary === page)
            primary = null
        } else {
            check(directory.remove(slot, {}, {}))
            val table = checkNotNull(cache)
            val cacheSlot = slot.key and CACHE_MASK
            if (table.pages[cacheSlot] === page) {
                table.indices[cacheSlot] = 0
                table.pages[cacheSlot] = null
            }
        }
    }

    fun move(source: Int, target: Int): Long {
        if (source == target) return 1L
        var work = 32L
        val sourceIndex = source ushr PAGE_SHIFT
        val sourcePage = locate(sourceIndex) { work += it } ?: return work
        val sourceSlot = source and PAGE_MASK
        val len = if (sourceSlot < sourcePage.lengths.size) sourcePage.lengths[sourceSlot] else 0
        if (len == 0) return work
        val srcStart = sourcePage.offsets[sourceSlot]
        val targetIndex = target ushr PAGE_SHIFT
        val targetSlot = target and PAGE_MASK
        if (sourceIndex == targetIndex) {
            sourcePage.growTo(targetSlot + 1)
            check(sourcePage.lengths[targetSlot] == 0)
            sourcePage.offsets[targetSlot] = srcStart
            sourcePage.lengths[targetSlot] = len
            if (trackScan) sourcePage.scan[targetSlot] = sourcePage.scan[sourceSlot]
            sourcePage.lengths[sourceSlot] = 0
            return work
        }
        val targetPage = locate(targetIndex) { work += it }
            ?: Page(pageCapacityFor(targetSlot + 1), slabCapacityFor(0, len), trackScan).also {
                install(targetIndex, it) { units -> work += units }
                work += it.lengths.size * (if (trackScan) 6L else 4L) + it.slab.size * 2L + 8L
            }
        work += targetPage.growthWork(targetSlot + 1, len)
        targetPage.growTo(targetSlot + 1)
        check(targetPage.lengths[targetSlot] == 0)
        targetPage.append(targetSlot, sourcePage.slab, srcStart, srcStart + len)
        if (trackScan) targetPage.scan[targetSlot] = sourcePage.scan[sourceSlot]
        sourcePage.lengths[sourceSlot] = 0
        sourcePage.liveLiterals -= len
        sourcePage.live--
        if (sourcePage.live == 0) empty(sourcePage)
        return work + len
    }

    fun trimTo(count: Int): Long {
        size = count
        var work = 1L
        emptied.drain({ work += it })
        val pageCount = if (count == 0) 0 else ((count - 1) ushr PAGE_SHIFT) + 1
        for (pageIdx in 0 until pageCount) {
            val page = locate(pageIdx) { work += it } ?: continue
            work += page.compactSlabIfSparse()
        }
        if (count > 0) {
            val page = locate((count - 1) ushr PAGE_SHIFT) { work += it }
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
        val pages = ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).coerceAtLeast(1L)
        budget.atomic(
            size * 8L + directory.size * 8L + pages * PAGE_SIZE * 2L,
            pages * (PAGE_SIZE * Long.SIZE_BYTES * 2L + 128L),
        )
    }

    // Reserves literal-copy, destination-slab growth, and sparse-slab compaction costs for the actual surviving
    // rows before the irreversible compaction remap begins.
    fun prepareRetainedRemap(budget: ReclamationPreparation, retained: BooleanArray) = usingBudget(budget) {
        val limit = minOf(size, retained.size)
        var survivors = 0
        var curSrcPageIdx = -1
        var curSrcPage: Page? = null
        var curDstPageIdx = -1
        var dstStayLits = 0L
        var dstMovedLits = 0L
        for (i in 0 until limit) {
            budget.visit()
            if (!retained[i]) continue
            val srcPageIdx = i ushr PAGE_SHIFT
            if (srcPageIdx != curSrcPageIdx) {
                curSrcPageIdx = srcPageIdx
                curSrcPage = pageAt(srcPageIdx)
            }
            val srcSlot = i and PAGE_MASK
            val page = curSrcPage
            val len = if (page != null && srcSlot < page.lengths.size) page.lengths[srcSlot] else 0
            val dstPageIdx = (survivors++) ushr PAGE_SHIFT
            if (dstPageIdx != curDstPageIdx) {
                if (curDstPageIdx >= 0) reserveDestinationPage(budget, curDstPageIdx, dstStayLits, dstMovedLits)
                curDstPageIdx = dstPageIdx
                dstStayLits = 0L
                dstMovedLits = 0L
            }
            if (srcPageIdx == dstPageIdx) dstStayLits += len else dstMovedLits += len
        }
        if (curDstPageIdx >= 0) reserveDestinationPage(budget, curDstPageIdx, dstStayLits, dstMovedLits)
    }

    private fun reserveDestinationPage(
        budget: ReclamationPreparation,
        dstPageIdx: Int,
        stayLits: Long,
        movedLits: Long,
    ) {
        val totalLits = stayLits + movedLits
        if (totalLits == 0L) return
        if (totalLits > Int.MAX_VALUE) throw ReclamationPreparation.Deferred
        if (movedLits == 0L) {
            val dstPage = pageAt(dstPageIdx) ?: return
            if (dstPage.slab.size <= NATIVE_PAYLOAD_MIN_SLAB_CAPACITY ||
                totalLits * NATIVE_PAYLOAD_SLAB_COMPACT_DIVISOR >= dstPage.slab.size.toLong()
            ) {
                return
            }
            val tightCap = maxOf(totalLits, NATIVE_PAYLOAD_MIN_SLAB_CAPACITY.toLong())
            val work = tightCap * 2L + totalLits + 4L
            val atomicUnits = (work + RECLAMATION_ATOMIC_PRICE - 1L) / RECLAMATION_ATOMIC_PRICE
            budget.atomic(atomicUnits, tightCap * Int.SIZE_BYTES)
            return
        }
        val cap = slabCapacityFor(0, totalLits.toInt()).toLong()
        // Beyond the last doubling, each incoming row can require another exact-size allocation and copy.
        val extra = if (totalLits > (1L shl (Int.SIZE_BITS - 2))) totalLits * PAGE_SIZE else 0L
        val work = movedLits + cap * 12L + PAGE_SIZE + extra * 3L
        val atomicUnits = (work + RECLAMATION_ATOMIC_PRICE - 1L) / RECLAMATION_ATOMIC_PRICE
        budget.atomic(atomicUnits, (cap * 2L + extra) * Int.SIZE_BYTES)
    }

    internal companion object {
        const val CACHE_MASK = NATIVE_PAYLOAD_CACHE_SIZE - 1
        const val PAGE_SHIFT = 6
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1

        fun slabCapacityFor(current: Int, needed: Int): Int {
            var cap = maxOf(current, NATIVE_PAYLOAD_MIN_SLAB_CAPACITY)
            while (cap < needed) {
                if (cap > Int.MAX_VALUE / 2) return needed
                cap *= 2
            }
            return cap
        }
    }
}
