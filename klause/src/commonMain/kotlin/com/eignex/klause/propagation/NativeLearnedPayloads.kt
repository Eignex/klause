package com.eignex.klause.propagation

import com.eignex.klause.util.MutableIntObjectIndex
import com.eignex.util.arrays.emptyIntArray

// Contiguous per-page slab storage for learned clauses. Each 64-row page packs its clauses' literals into one
// flat IntArray slab so BCP and conflict analysis avoid per-clause heap objects while retaining independent
// page release and bounded directory cleanup.
internal class NativeLearnedPayloads(private val state: PropagationState? = null) {
    internal class Page(capacity: Int, initialSlabCapacity: Int) {
        var offsets = IntArray(capacity)
        var lengths = IntArray(capacity)
        var slab = IntArray(initialSlabCapacity)
        var slabUsed = 0
        var liveLiterals = 0
        var live = 0
        var queued = 0
        var slot: MutableIntObjectIndex.Slot<Page>? = null
        var next: Page? = null

        fun growthWork(required: Int, addedLiterals: Int): Long {
            var work = 0L
            if (required > lengths.size) work += capacityFor(required) * 4L + lengths.size * 2L + 4L
            val neededSlab = slabUsed + addedLiterals
            if (neededSlab > slab.size) {
                work += if (liveLiterals == slabUsed) {
                    slabCapacityFor(slab.size, neededSlab) * 2L + slabUsed + 4L
                } else {
                    slabCapacityFor(0, liveLiterals + addedLiterals) * 2L + liveLiterals + lengths.size + 4L
                }
            }
            return work
        }

        fun growTo(required: Int) {
            if (required > lengths.size) {
                val cap = capacityFor(required)
                offsets = offsets.copyOf(cap)
                lengths = lengths.copyOf(cap)
            }
        }

        fun ensureSlab(addedLiterals: Int): Long {
            val needed = slabUsed + addedLiterals
            if (needed <= slab.size) return 0L
            if (liveLiterals == slabUsed) {
                val cap = slabCapacityFor(slab.size, needed)
                val work = cap * 2L + slabUsed + 4L
                slab = slab.copyOf(cap)
                return work
            }
            val cap = slabCapacityFor(0, liveLiterals + addedLiterals)
            val nextSlab = IntArray(cap)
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
            return cap * 2L + dst + lengths.size + 4L
        }

        fun compactSlabIfSparse(): Long {
            if (live == 0) return 0L
            if (slab.size <= NATIVE_PAYLOAD_MIN_SLAB_CAPACITY ||
                liveLiterals.toLong() * NATIVE_PAYLOAD_SLAB_COMPACT_DIVISOR >= slab.size.toLong()
            ) {
                return 0L
            }
            val tightCap = maxOf(liveLiterals, NATIVE_PAYLOAD_MIN_SLAB_CAPACITY)
            val nextSlab = IntArray(tightCap)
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
            return tightCap * 2L + dst + 4L
        }
    }

    private val directory = MutableIntObjectIndex<Page>()
    private var primary: Page? = null
    private val cachedIndices = IntArray(NATIVE_PAYLOAD_CACHE_SIZE)
    private val cachedPages = arrayOfNulls<Page>(NATIVE_PAYLOAD_CACHE_SIZE)
    private var emptyHead: Page? = null
    private var emptyTail: Page? = null
    private var budget: ReclamationPreparation? = null
    var size = 0
        private set
    val preparationWork: Long get() = 46L + cachedIndices.size * 2L + cachedPages.size * 2L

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
        val cacheSlot = index and CACHE_MASK
        if (cachedIndices[cacheSlot] == index) return cachedPages[cacheSlot]
        val page = directory.lookup(index, visit)
        cachedIndices[cacheSlot] = index
        cachedPages[cacheSlot] = page
        return page
    }

    private fun pageAt(index: Int): Page? {
        if (index == 0) return primary
        val cacheSlot = index and CACHE_MASK
        if (cachedIndices[cacheSlot] == index) return cachedPages[cacheSlot]
        return locate(index) { units ->
            val active = budget
            if (active != null) active.visit(units) else state?.let { it.work += units }
        }
    }

    fun pageFor(index: Int): Page = checkNotNull(pageAt(index ushr PAGE_SHIFT))

    fun pageOrNull(index: Int): Page? = pageAt(index ushr PAGE_SHIFT)

    fun admissionWork(literals: Int): Long {
        val index = size ushr PAGE_SHIFT
        val required = (size and PAGE_MASK) + 1
        var lookup = 0L
        val page = locate(index) { lookup += it }
        val insertion = if (page != null || index == 0) 0L else if (directory.size == 0) 8L else
            (Int.SIZE_BITS - index.countLeadingZeroBits()) * 2L + 18L
        val allocation = page?.growthWork(required, literals)
            ?: (capacityFor(required) * 4L + slabCapacityFor(0, literals) * 2L + 8L)
        return literals * 2L + (if (index == 0) 12L else 14L) + lookup + insertion + allocation
    }

    fun add(literals: IntArray) {
        val index = size ushr PAGE_SHIFT
        val slot = size and PAGE_MASK
        val page = pageAt(index) ?: Page(capacityFor(slot + 1), slabCapacityFor(0, literals.size)).also {
            install(index, it) {}
        }
        page.growTo(slot + 1)
        page.ensureSlab(literals.size)
        val start = page.slabUsed
        literals.copyInto(page.slab, destinationOffset = start)
        page.offsets[slot] = start
        page.lengths[slot] = literals.size
        page.slabUsed = start + literals.size
        page.liveLiterals += literals.size
        page.live++
        size++
    }

    private fun install(index: Int, page: Page, insertionWork: (Long) -> Unit) {
        if (index == 0) primary = page else {
            page.slot = directory.getOrPutSlot(index) { page }
            insertionWork(directory.lastWork)
            val cacheSlot = index and CACHE_MASK
            cachedIndices[cacheSlot] = index
            cachedPages[cacheSlot] = page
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
        page.slab = emptyIntArray()
        page.slabUsed = 0
        page.liveLiterals = 0
        if (page.queued != 0) return
        page.queued = 1
        if (emptyTail == null) emptyHead = page else checkNotNull(emptyTail).next = page
        emptyTail = page
    }

    fun sweepDirectory(budget: ReclamationPreparation) {
        while (true) {
            val page = emptyHead ?: return
            budget.visit(unlinkingWork(page))
            budget.visit(0L)
            unlinkEmpty(page)
            budget.advanced()
        }
    }

    private fun unlinkingWork(page: Page): Long = when {
        page.live != 0 -> 8L
        page.slot == null -> 12L
        else -> 24L
    }

    private fun unlinkEmpty(page: Page) {
        emptyHead = page.next
        if (emptyHead == null) emptyTail = null
        page.next = null
        page.queued = 0
        if (page.live != 0) return
        val slot = page.slot
        val cacheSlot = slot?.let { it.key and CACHE_MASK } ?: -1
        if (slot == null) {
            check(primary === page)
            primary = null
        } else {
            check(directory.remove(slot, {}, {}))
        }
        if (cacheSlot >= 0 && cachedPages[cacheSlot] === page) {
            cachedIndices[cacheSlot] = 0
            cachedPages[cacheSlot] = null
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
            sourcePage.lengths[sourceSlot] = 0
            return work
        }
        val targetPage = locate(targetIndex) { work += it }
            ?: Page(capacityFor(targetSlot + 1), slabCapacityFor(0, len)).also {
                install(targetIndex, it) { units -> work += units }
                work += it.lengths.size * 4L + it.slab.size * 2L + 8L
            }
        work += targetPage.growthWork(targetSlot + 1, len)
        targetPage.growTo(targetSlot + 1)
        targetPage.ensureSlab(len)
        check(targetPage.lengths[targetSlot] == 0)
        val dstStart = targetPage.slabUsed
        sourcePage.slab.copyInto(
            targetPage.slab,
            destinationOffset = dstStart,
            startIndex = srcStart,
            endIndex = srcStart + len,
        )
        targetPage.offsets[targetSlot] = dstStart
        targetPage.lengths[targetSlot] = len
        targetPage.slabUsed = dstStart + len
        targetPage.liveLiterals += len
        targetPage.live++
        sourcePage.lengths[sourceSlot] = 0
        sourcePage.liveLiterals -= len
        sourcePage.live--
        if (sourcePage.live == 0) empty(sourcePage)
        return work + len
    }

    fun trimTo(count: Int): Long {
        var work = 1L
        size = count
        while (emptyHead != null) {
            val page = checkNotNull(emptyHead)
            work += unlinkingWork(page)
            unlinkEmpty(page)
        }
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
                work += required * 4L + 4L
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
        var dstStayLits = 0
        var dstMovedLits = 0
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
                dstStayLits = 0
                dstMovedLits = 0
            }
            if (srcPageIdx == dstPageIdx) dstStayLits += len else dstMovedLits += len
        }
        if (curDstPageIdx >= 0) reserveDestinationPage(budget, curDstPageIdx, dstStayLits, dstMovedLits)
    }

    private fun reserveDestinationPage(
        budget: ReclamationPreparation,
        dstPageIdx: Int,
        stayLits: Int,
        movedLits: Int,
    ) {
        val totalLits = stayLits + movedLits
        if (totalLits == 0) return
        if (movedLits == 0) {
            val dstPage = pageAt(dstPageIdx) ?: return
            if (dstPage.slab.size <= NATIVE_PAYLOAD_MIN_SLAB_CAPACITY ||
                totalLits.toLong() * NATIVE_PAYLOAD_SLAB_COMPACT_DIVISOR >= dstPage.slab.size.toLong()
            ) {
                return
            }
            val tightCap = maxOf(totalLits, NATIVE_PAYLOAD_MIN_SLAB_CAPACITY).toLong()
            val work = tightCap * 2L + totalLits + 4L
            val atomicUnits = (work + RECLAMATION_ATOMIC_PRICE - 1L) / RECLAMATION_ATOMIC_PRICE
            budget.atomic(atomicUnits, tightCap * Int.SIZE_BYTES)
            return
        }
        val cap = slabCapacityFor(0, totalLits).toLong()
        val work = movedLits.toLong() + cap * 12L + PAGE_SIZE
        val atomicUnits = (work + RECLAMATION_ATOMIC_PRICE - 1L) / RECLAMATION_ATOMIC_PRICE
        budget.atomic(atomicUnits, cap * 2L * Int.SIZE_BYTES)
    }

    internal companion object {
        const val CACHE_MASK = NATIVE_PAYLOAD_CACHE_SIZE - 1
        const val PAGE_SHIFT = 6
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1

        fun capacityFor(count: Int): Int = 1 shl (Int.SIZE_BITS - (count - 1).countLeadingZeroBits())

        fun slabCapacityFor(current: Int, needed: Int): Int {
            var cap = maxOf(current, NATIVE_PAYLOAD_MIN_SLAB_CAPACITY)
            while (cap < needed) cap = cap shl 1
            return cap
        }
    }
}
