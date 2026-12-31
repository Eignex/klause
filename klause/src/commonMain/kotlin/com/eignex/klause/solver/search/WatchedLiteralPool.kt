package com.eignex.klause.solver.search

import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.jvm.JvmField

// Bit 31 of the low word flags binary clauses so BCP handles them directly from the inline blocker without
// dereferencing clause storage or watch positions; bit 63 stays free for replacement-page presence.
internal const val WATCH_BINARY_BIT: Int = Int.MIN_VALUE
internal const val WATCH_CLAUSE_MASK: Int = Int.MAX_VALUE

internal inline fun packWatchPosting(blocker: Int, clause: Int, binary: Boolean = false): Long {
    val low = if (binary) clause or WATCH_BINARY_BIT else clause
    return (blocker.toLong() shl 32) or (low.toLong() and 0xFFFF_FFFFL)
}

internal inline fun watchPostingBlocker(entry: Long): Int = (entry ushr 32).toInt()
internal inline fun watchPostingClause(entry: Long): Int = entry.toInt() and WATCH_CLAUSE_MASK
internal inline fun watchPostingIsBinary(entry: Long): Boolean = entry.toInt() < 0

// Selects two watch indices for a clause of length >= 2: up to two non-false literals, falling back to
// the highest decision-level false literals so backjumping restores the watch invariant.
// Invokes [onSelected] with `(w0, w1, openCount)` where `openCount` is 0 (conflict), 1 (unit), or 2 (open).
@Suppress("LongParameterList")
internal inline fun selectTwoWatches(
    literals: IntArray,
    start: Int,
    len: Int,
    isFalse: (Int) -> Boolean,
    levelOf: (Int) -> Int,
    onSelected: (w0: Int, w1: Int, openCount: Int) -> Unit,
) {
    var w0 = -1
    var w1 = -1
    for (k in 0 until len) {
        if (!isFalse(literals[start + k])) {
            if (w0 < 0) {
                w0 = k
            } else {
                w1 = k
                break
            }
        }
    }
    when {
        w0 < 0 -> {
            val first = highestLevelWatchIndex(literals, start, len, excluded = -1, levelOf = levelOf)
            val second = highestLevelWatchIndex(literals, start, len, excluded = first, levelOf = levelOf)
            onSelected(first, second, 0)
        }
        w1 < 0 -> {
            val second = highestLevelWatchIndex(literals, start, len, excluded = w0, levelOf = levelOf)
            onSelected(w0, second, 1)
        }
        else -> onSelected(w0, w1, 2)
    }
}

// A false watch must retract with the deepest premise: otherwise a backjump can leave it false while an
// unwatched premise becomes open, and assigning that premise again misses a unit.
internal inline fun highestLevelWatchIndex(
    literals: IntArray,
    start: Int,
    len: Int,
    excluded: Int,
    levelOf: (Int) -> Int,
): Int {
    var best = -1
    var bestLevel = -1
    for (k in 0 until len) {
        if (k == excluded) continue
        val lvl = levelOf(literals[start + k])
        if (best < 0 || lvl > bestLevel) {
            best = k
            bestLevel = lvl
        }
    }
    return best
}

// Scans `[scanStart, len)` then `[0, scanStart)` for a non-false literal other than [watchA] and [watchB],
// without wrap branches inside the inner loops. Returns the relative index, or -1 when all other literals are false.
@Suppress("LongParameterList")
internal inline fun findCircularWatchReplacement(
    literals: IntArray,
    start: Int,
    len: Int,
    watchA: Int,
    watchB: Int,
    scanStart: Int,
    isFalse: (Int) -> Boolean,
): Int {
    val end = start + len
    val mid = start + scanStart
    val posA = start + watchA
    val posB = start + watchB
    var p = mid
    while (p < end) {
        if (p != posA && p != posB && !isFalse(literals[p])) return p - start
        p++
    }
    p = start
    while (p < mid) {
        if (p != posA && p != posB && !isFalse(literals[p])) return p - start
        p++
    }
    return -1
}

// Evaluates a clause slice for recheck: `truth` returns 1 for true, 0 for false, negative for unassigned.
// Invokes [onEvaluated] with `openCount` in {0 = conflict, 1 = unit, 2 = satisfied or >= 2 open}.
@Suppress("LongParameterList")
internal inline fun evaluateClauseSlice(
    literals: IntArray,
    start: Int,
    len: Int,
    truth: (Int) -> Int,
    levelOf: (Int) -> Int,
    onEvaluated: (openCount: Int, unitLit: Int, unitIdx: Int, maxFalseLevel: Int, secondFalseLevel: Int) -> Unit,
) {
    var unitLit = -1
    var unitIdx = -1
    var open = 0
    var maxFalseLevel = 0
    var secondFalseLevel = 0
    for (k in 0 until len) {
        val lit = literals[start + k]
        val t = truth(lit)
        if (t == 1) {
            open = 2
            break
        }
        if (t < 0) {
            unitLit = lit
            unitIdx = k
            if (++open == 2) break
        } else {
            val lvl = levelOf(lit)
            if (lvl >= maxFalseLevel) {
                secondFalseLevel = maxFalseLevel
                maxFalseLevel = lvl
            } else if (lvl > secondFalseLevel) {
                secondFalseLevel = lvl
            }
        }
    }
    onEvaluated(open, unitLit, unitIdx, maxFalseLevel, secondFalseLevel)
}

// Dense per-literal flat LongArray watch table with per-literal retired dirty bits, incremental budgeted
// retired sweeping, and compaction remapping. Postings use the shared [packWatchPosting] format.
internal class FlatWatchTable(
    internal val initialDirectoryCapacity: Int,
    internal val initialListCapacity: Int,
    internal val trimDivisor: Int,
) {
    @JvmField
    var lists: Array<LongArray?> = emptyArray()

    @JvmField
    var sizes: IntArray = emptyIntArray()

    internal val retiredBits = DynamicBits()

    // Incremental watch-cleanup cursor for [sweepRetired].
    internal var cleanupLit = 0
    internal var cleanupIndex = 0
    internal var cleanupEpoch = -1
    internal var cleanupListEpoch = 0

    inline fun ensureCapacity(lit: Int, charge: (Long) -> Unit) {
        if (lit < lists.size) return
        val oldCap = lists.size
        var newCap = if (oldCap == 0) initialDirectoryCapacity else oldCap
        while (newCap <= lit) newCap = if (newCap > Int.MAX_VALUE / 2) lit + 1 else newCap * 2
        charge(newCap.toLong())
        lists = lists.copyOf(newCap)
        sizes = sizes.copyOf(newCap)
        retiredBits.ensureCapacity(newCap)
    }

    inline fun add(lit: Int, clause: Int, blocker: Int, binary: Boolean, charge: (Long) -> Unit) {
        ensureCapacity(lit, charge)
        val size = sizes[lit]
        var arr = lists[lit]
        if (arr == null) {
            arr = LongArray(initialListCapacity)
            lists[lit] = arr
            charge(initialListCapacity.toLong())
        } else if (size == arr.size) {
            val next = arr.size * 2
            arr = arr.copyOf(next)
            lists[lit] = arr
            charge(next.toLong())
        }
        arr[size] = packWatchPosting(blocker, clause, binary)
        sizes[lit] = size + 1
        charge(1L)
    }

    fun markRetired(lit: Int) {
        if (lit !in lists.indices || sizes[lit] == 0) return
        retiredBits.set(lit)
    }

    fun hasRetired(lit: Int): Boolean = retiredBits.getOrFalse(lit)

    fun clearRetired(lit: Int) = retiredBits.clear(lit)

    fun resetCleanupIfActive(lit: Int) {
        if (lit == cleanupLit) cleanupIndex = 0
    }

    inline fun forEachBinaryPartner(
        lit: Int,
        onVisit: () -> Unit,
        isRetired: (Int) -> Boolean,
        action: (other: Int) -> Unit,
    ) {
        if (lit !in lists.indices) return
        val size = sizes[lit]
        if (size == 0) return
        val list = lists[lit] ?: return
        for (i in 0 until size) {
            onVisit()
            val entry = list[i]
            if (!watchPostingIsBinary(entry)) continue
            if (isRetired(watchPostingClause(entry))) continue
            action(watchPostingBlocker(entry))
        }
    }

    fun trimSparseList(lit: Int, list: LongArray, size: Int, budget: ReclamationPreparation) {
        if (size == 0) {
            lists[lit] = null
            return
        }
        if (list.size <= initialListCapacity || size * trimDivisor >= list.size) return
        val target = maxOf(size, initialListCapacity)
        val trimWork = 5L + target * 2L
        val trimScratch = target.toLong() * Long.SIZE_BYTES
        if (budget.supports(trimWork, trimScratch)) {
            budget.fund(trimWork, trimScratch)
            lists[lit] = list.copyOf(target)
        }
    }

    inline fun sweepRetired(
        retiredCount: Int,
        budget: ReclamationPreparation,
        isRetired: (Int) -> Boolean,
    ) {
        if (retiredCount == 0) return
        if (cleanupEpoch < 0) {
            if (cleanupEpoch.inv() == retiredCount) return
            budget.fund(4L)
            cleanupEpoch = retiredCount
        }
        while (cleanupLit < lists.size) {
            budget.fund(4L)
            val lit = cleanupLit
            val holdsRetired = hasRetired(lit)
            if (cleanupIndex == 0) cleanupListEpoch = retiredCount
            val list = lists[lit]
            val size = sizes[lit]
            if (!holdsRetired || list == null || cleanupIndex >= size) {
                if (list != null) trimSparseList(lit, list, size, budget)
                if (holdsRetired && cleanupListEpoch == retiredCount) clearRetired(lit)
                cleanupLit++
                cleanupIndex = 0
            } else {
                val clause = watchPostingClause(list[cleanupIndex])
                if (isRetired(clause)) {
                    budget.fund(4L)
                    val last = size - 1
                    list[cleanupIndex] = list[last]
                    sizes[lit] = last
                } else {
                    cleanupIndex++
                }
            }
            budget.advanced()
        }
        budget.fund(4L)
        cleanupEpoch = cleanupEpoch.inv()
        cleanupLit = 0
        cleanupIndex = 0
    }

    fun prepareRemap(budget: ReclamationPreparation) {
        for (lit in lists.indices) {
            budget.visit()
            if (lists[lit] == null) continue
            val size = sizes[lit]
            budget.atomic(size.toLong() + 2L, size.toLong() * Long.SIZE_BYTES)
        }
    }

    inline fun remap(remap: IntArray, retiredSurvivors: Boolean, charge: (Long) -> Unit) {
        for (lit in lists.indices) {
            charge(1L)
            val list = lists[lit] ?: continue
            val size = sizes[lit]
            var w = 0
            for (r in 0 until size) {
                charge(1L)
                val entry = list[r]
                val oldIdx = watchPostingClause(entry)
                val nextIdx = if (oldIdx in remap.indices) remap[oldIdx] else -1
                if (nextIdx < 0) continue
                list[w++] = packWatchPosting(watchPostingBlocker(entry), nextIdx, watchPostingIsBinary(entry))
            }
            sizes[lit] = w
            if (w == 0) {
                lists[lit] = null
                clearRetired(lit)
            } else {
                if (list.size > initialListCapacity && w * trimDivisor < list.size) {
                    val target = maxOf(w, initialListCapacity)
                    lists[lit] = list.copyOf(target)
                    charge(target * 2L)
                }
                if (retiredSurvivors) markRetired(lit) else clearRetired(lit)
            }
        }
        cleanupLit = 0
        cleanupIndex = 0
        cleanupEpoch = -1
        cleanupListEpoch = 0
    }

    fun postingSize(lit: Int): Int = if (lit in sizes.indices) sizes[lit] else 0

    fun backingCapacity(lit: Int): Int = if (lit in lists.indices) lists[lit]?.size ?: 0 else 0
}

internal fun interface LiteralLevelLookup {
    // 0 when the literal's variable is unassigned.
    fun levelOf(literal: Int): Int
}

// The store owns the watch invariant; the host owns what an implication or a conflict means.
internal interface ClauseWatchHost : LiteralLevelLookup {
    fun truth(literal: Int): Boolean?

    fun implied(clause: Int, literal: Int): ComponentResult

    fun conflicted(clause: Int): ComponentResult
}

// Clause literals and the watch lists over them. Watched literals sit at positions zero and one, with blocker
// literals packed in watch postings so satisfied clauses skip clause reads. Two-watched-literal scheme of
// Moskewicz, Madigan, Zhao, Zhang and Malik, "Chaff: Engineering an Efficient SAT Solver", DAC 2001,
// https://doi.org/10.1145/378239.379017.
//
// The inline functions take what differs between stores as lambdas, so neither store pays a call or a branch per watch.
internal abstract class WatchedLiteralPool(
    private val denseLimit: Int,
    initialDense: Int,
) {
    @JvmField
    protected val clauses = ClausePages(stagedPageGrowth = true)

    // Keep the reclamation boundary independent of which pages have actually received a watch.
    protected var denseWatchCount = initialDense
        private set
    private var watchPages = arrayOfNulls<Array<LongArrayList?>>(pageCount(initialDense))
    private var sparseWatches: MutableIntObjectMap<LongArrayList>? = null

    private fun pageCount(size: Int): Int = (size + WATCH_PAGE_MASK) ushr WATCH_PAGE_SHIFT

    protected fun denseWatchAt(literal: Int): LongArrayList? =
        watchPages[literal ushr WATCH_PAGE_SHIFT]?.get(literal and WATCH_PAGE_MASK)

    protected fun clearDenseWatches() {
        for (page in watchPages) {
            if (page != null) for (list in page) list?.clear()
        }
    }

    protected fun watchesOf(literal: Int): LongArrayList? =
        if (literal in 0 until denseWatchCount) denseWatchAt(literal) else sparseList(literal, create = false)

    protected open fun sparseList(literal: Int, create: Boolean): LongArrayList? {
        if (!create) return sparseWatches?.get(literal)
        val sparse = sparseWatches ?: MutableIntObjectMap<LongArrayList>().also { sparseWatches = it }
        return sparse.getOrPut(literal) { LongArrayList(INITIAL_WATCH_CAPACITY) }
    }

    protected fun addWatch(literal: Int, blocker: Int, clause: Int, binary: Boolean): Int {
        val list = if (literal in 0 until denseLimit) {
            if (literal >= denseWatchCount) {
                val nextSize = maxOf(literal + 1, denseWatchCount * 2, LEARNED_INITIAL_WATCH_TABLE_SIZE)
                    .coerceAtMost(denseLimit)
                val pages = pageCount(nextSize)
                if (pages > watchPages.size) watchPages = watchPages.copyOf(pages)
                denseWatchCount = nextSize
            }
            val index = literal ushr WATCH_PAGE_SHIFT
            val page = watchPages[index] ?: arrayOfNulls<LongArrayList>(WATCH_PAGE_MASK + 1)
                .also { watchPages[index] = it }
            val slot = literal and WATCH_PAGE_MASK
            page[slot] ?: LongArrayList(INITIAL_WATCH_CAPACITY).also { page[slot] = it }
        } else {
            checkNotNull(sparseList(literal, create = true))
        }
        val pos = list.size
        list.add(packWatch(blocker, clause, binary))
        return pos
    }

    // Resumable top-2 watch-ordering scan over one clause's literals, storing offsets relative to clause start so
    // page compaction and short work grants make monotonic progress without moving a literal before completion.
    protected class WatchOrder {
        var clause = -1
        var host: ClauseWatchHost? = null
        var trailSize = -1
        var offset = 0
        var best0Offset = 0
        var best0Rank = Int.MIN_VALUE
        var best1Offset = 1
        var best1Rank = Int.MIN_VALUE

        fun matches(clauseId: Int, watchHost: ClauseWatchHost, currentTrailSize: Int): Boolean =
            clause == clauseId && host === watchHost && trailSize == currentTrailSize

        fun bind(clauseId: Int, watchHost: ClauseWatchHost, currentTrailSize: Int) {
            clause = clauseId
            host = watchHost
            trailSize = currentTrailSize
        }

        fun save(nextOffset: Int, firstOffset: Int, firstRank: Int, secondOffset: Int, secondRank: Int) {
            offset = nextOffset
            best0Offset = firstOffset
            best0Rank = firstRank
            best1Offset = secondOffset
            best1Rank = secondRank
        }

        fun reset() {
            clause = -1
            host = null
            trailSize = -1
            offset = 0
        }
    }

    @Suppress("LongParameterList")
    protected fun canResumeOrder(
        order: WatchOrder?,
        clause: Int,
        host: ClauseWatchHost,
        trailSize: Int,
        literals: IntArray,
        start: Int,
        len: Int,
    ): Boolean = order != null &&
        order.matches(clause, host, trailSize) &&
        order.offset in 2 until len &&
        (
            trailSize >= 0 ||
                (
                    watchRank(literals[start + order.best0Offset], host) == order.best0Rank &&
                        watchRank(literals[start + order.best1Offset], host) == order.best1Rank
                    )
            )

    // Among falsified literals the deepest is preferred: it is unassigned first, so the watch stays
    // valid after a backjump. Leaves [literals] unchanged if [stopped] interrupts or [charge] throws.
    @Suppress("LongParameterList")
    protected inline fun orderWatches(
        literals: IntArray,
        start: Int,
        end: Int,
        host: ClauseWatchHost,
        stopped: () -> Boolean = { false },
        order: WatchOrder? = null,
        clause: Int = -1,
        trailSize: Int = -1,
        charge: (Long) -> Unit,
    ): Boolean {
        val len = end - start
        if (len <= 1) return true
        var best0Offset: Int
        var best0Rank: Int
        var best1Offset: Int
        var best1Rank: Int
        var offset: Int
        if (canResumeOrder(order, clause, host, trailSize, literals, start, len)) {
            val saved = checkNotNull(order)
            best0Offset = saved.best0Offset
            best0Rank = saved.best0Rank
            best1Offset = saved.best1Offset
            best1Rank = saved.best1Rank
            offset = saved.offset
            saved.reset()
        } else {
            order?.reset()
            val rank0 = watchRank(literals[start], host)
            val rank1 = watchRank(literals[start + 1], host)
            charge(1L)
            val secondBetter = rank1 > rank0
            best0Offset = if (secondBetter) 1 else 0
            best0Rank = if (secondBetter) rank1 else rank0
            best1Offset = if (secondBetter) 0 else 1
            best1Rank = if (secondBetter) rank0 else rank1
            offset = 2
        }
        var steps = 0
        while (offset < len && (best0Rank < Int.MAX_VALUE || best1Rank < Int.MAX_VALUE)) {
            if (++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                if (stopped()) {
                    order?.bind(clause, host, trailSize)
                    order?.save(offset, best0Offset, best0Rank, best1Offset, best1Rank)
                    return false
                }
                steps = 1
            }
            charge(1L)
            val rank = watchRank(literals[start + offset], host)
            if (rank > best0Rank) {
                best1Offset = best0Offset
                best1Rank = best0Rank
                best0Offset = offset
                best0Rank = rank
            } else if (rank > best1Rank) {
                best1Offset = offset
                best1Rank = rank
            }
            offset++
        }
        swapLiterals(literals, start, start + best0Offset)
        swapLiterals(literals, start + 1, start + if (best1Offset == 0) best0Offset else best1Offset)
        return true
    }

    protected fun swapLiterals(literals: IntArray, a: Int, b: Int) {
        val moved = literals[a]
        literals[a] = literals[b]
        literals[b] = moved
    }

    // A stopped scan may leave holes between the compacted prefix and the unread suffix.
    // Marking those slots lets a retraction or a list edit invalidate the cursor in constant time.
    protected class WatchScan {
        var list: LongArrayList? = null
        var steps = 0
        var source = 0
        var target = 0
        var offset = 0

        fun pause(watching: LongArrayList, read: Int, write: Int, next: Int = 0): ComponentResult {
            list = watching
            source = read
            target = write
            offset = next
            return ComponentResult.Indeterminate
        }

        fun reset() {
            list = null
            offset = 0
        }
    }

    // Visits the clauses in [watching], the list of [falsified], until one is not consistent. `admit` drops an entry's
    // watch by returning false. `truth` is 1 for a true literal, 0 for a false one and negative for an unassigned one.
    @Suppress("LongParameterList")
    protected inline fun propagateWatches(
        falsified: Int,
        watching: LongArrayList,
        admit: (Long) -> Boolean,
        truth: (Int) -> Int,
        isFalse: (Int) -> Boolean,
        charge: (Long) -> Unit,
        imply: (Int, Int) -> ComponentResult,
        conflict: (Int) -> ComponentResult,
        scan: WatchScan? = null,
        stopped: () -> Boolean = { false },
        onSwapWatches: (Int, Int) -> Unit = { _, _ -> },
        onWatchReplaced: (Int, Int) -> Unit = { _, _ -> },
        onWatchMoved: (Long, Int, Int) -> Unit = { _, _, _ -> },
    ): ComponentResult {
        val resume = scan?.list === watching
        var source = if (resume) checkNotNull(scan).source else 0
        var target = if (resume) checkNotNull(scan).target else 0
        var offset = if (resume) checkNotNull(scan).offset else 0
        scan?.reset()
        var steps = scan?.steps ?: 0
        val watchCount = watching.size
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < watchCount) {
            if (scan != null && ++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                if (stopped()) return scan.pause(watching, source, target)
                steps = 1
            }
            val entry = watching[source]
            if ((scan != null && entry == DEAD_WATCH) || !admit(entry)) {
                if (scan != null) watching[source] = DEAD_WATCH
                offset = 0
                source++
                continue
            }
            val blocker = watchBlocker(entry)
            val blockerTruth = truth(blocker)
            if (blockerTruth == 1) {
                if (target != source) {
                    watching[target] = entry
                    onWatchMoved(entry, source, target)
                    if (scan != null) watching[source] = DEAD_WATCH
                }
                target++
                source++
                offset = 0
                continue
            }
            val clause = watchClause(entry)
            var retained = entry
            if (watchIsBinary(entry)) {
                outcome = if (blockerTruth == 0) conflict(clause) else imply(clause, blocker)
            } else {
                val page = clauses.pageFor(clause)
                val slot = clause and ClausePages.PAGE_MASK
                val literals = page.slab
                val start = page.offsets[slot]
                val end = start + page.lengths[slot]
                if (literals[start] == falsified) {
                    literals[start] = literals[start + 1]
                    literals[start + 1] = falsified
                    onSwapWatches(clause, source)
                }
                val other = literals[start]
                val otherTruth = if (other == blocker) blockerTruth else truth(other)
                retained = packWatch(other, clause, binary = false)
                if (otherTruth != 1) {
                    var position = start + maxOf(2, offset)
                    while (position < end) {
                        if (scan != null && ++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                            if (stopped()) return scan.pause(watching, source, target, position - start)
                            steps = 1
                        }
                        charge(1L)
                        if (!isFalse(literals[position])) break
                        position++
                    }
                    if (position < end) {
                        val moved = literals[position]
                        literals[start + 1] = moved
                        literals[position] = falsified
                        charge(2L)
                        val addedPos = addWatch(moved, blocker = other, clause = clause, binary = false)
                        onWatchReplaced(clause, addedPos)
                        if (scan != null) watching[source] = DEAD_WATCH
                        source++
                        offset = 0
                        continue
                    }
                    outcome = if (otherTruth == 0) conflict(clause) else imply(clause, other)
                }
            }
            if (scan != null && outcome is ComponentResult.Indeterminate) {
                return scan.pause(watching, source, target)
            }
            if (target != source || retained != entry) watching[target] = retained
            if (target != source) {
                onWatchMoved(retained, source, target)
                if (scan != null) watching[source] = DEAD_WATCH
            }
            target++
            source++
            offset = 0
            if (outcome !is ComponentResult.Consistent) break
        }
        if (target != source) {
            while (source < watchCount) {
                if (scan != null && ++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                    if (stopped()) return outcome
                    steps = 1
                }
                charge(1L)
                val movedEntry = watching[source]
                watching[target] = movedEntry
                onWatchMoved(movedEntry, source, target)
                if (scan != null) watching[source] = DEAD_WATCH
                target++
                source++
            }
            watching.truncateTo(target)
        }
        scan?.steps = steps
        return outcome
    }

    protected fun watchRank(literal: Int, host: ClauseWatchHost): Int = when (host.truth(literal)) {
        true -> Int.MAX_VALUE
        null -> Int.MAX_VALUE - 1
        false -> host.levelOf(literal)
    }

    companion object {
        const val DEAD_WATCH = -1L

        fun packWatch(blocker: Int, clause: Int, binary: Boolean): Long = packWatchPosting(blocker, clause, binary)
        fun watchBlocker(entry: Long): Int = watchPostingBlocker(entry)
        fun watchClause(entry: Long): Int = watchPostingClause(entry)
        fun watchIsBinary(entry: Long): Boolean = watchPostingIsBinary(entry)
    }
}
