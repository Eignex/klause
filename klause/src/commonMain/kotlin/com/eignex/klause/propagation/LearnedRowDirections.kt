package com.eignex.klause.propagation

// Learned rows grouped by direction hash, so a resolvent's duplicate test visits only rows that share its direction.
// Each bucket chains one representative per hash, and rows of that hash hang off their representative. Linear hashing
// (Litwin, VLDB 1980) keeps at most one row per bucket on average and at most two buckets per row: an insertion splits
// at most one bucket and a removal merges at most two, so no operation rehashes the table, and a split moves whole
// groups. Buckets live in fixed pages behind a doubling directory, as the row slots of [LearnedIntegerRows] do, and
// keep their tails so a merge splices.
internal class LearnedRowDirections {
    private var heads: Array<Array<LearnedIntegerPropagator?>?> = emptyArray()
    private var tails: Array<Array<LearnedIntegerPropagator?>?> = emptyArray()
    private var pages = 0
    private var level = 0
    private var split = 0
    var size = 0
        private set
    private val buckets: Int get() = (1 shl level) + split
    private val neededPages: Int get() = if (size == 0) 0 else ((buckets - 1) ushr PAGE_SHIFT) + 1

    val referenceCapacity: Long get() = 2L * heads.size + 2L * pages * PAGE_SIZE

    // Merges release pages, and [trim] releases the directory once it is more than twice what the live pages need, so
    // trimming a store that keeps most of its rows copies nothing here.
    private val trimsDirectory: Boolean get() = heads.size > 2 * neededPages
    val trimmingSlots: Long get() = if (trimsDirectory) neededPages * 2L else 0L
    val trimmingWork: Long get() = if (trimsDirectory) trimmingSlots + 1L else 0L

    // Visits the rows whose direction hash is [hash] until [visit] holds; returns whether it did.
    fun forEachSameHash(hash: Int, visit: (LearnedIntegerPropagator) -> Boolean): Boolean {
        if (size == 0) return false
        var row = representative(bucketOf(hash), hash) ?: return false
        while (true) {
            if (visit(row)) return true
            row = row.sameNext ?: return false
        }
    }

    // Returns the work of the insertion and of the split it triggers.
    fun insert(row: LearnedIntegerPropagator): Long {
        var work = 1L
        if (heads.isEmpty()) work += ensureBucket(0)
        val hash = row.row.directionHash
        val bucket = bucketOf(hash)
        var group = head(bucket)
        while (group != null && group.row.directionHash != hash) {
            work++
            group = group.directionNext
        }
        if (group == null) {
            row.directionRepresentative = true
            row.samePrevious = null
            row.sameNext = null
            append(bucket, row)
        } else {
            row.directionRepresentative = false
            row.directionPrevious = null
            row.directionNext = null
            row.samePrevious = group
            row.sameNext = group.sameNext
            group.sameNext?.samePrevious = row
            group.sameNext = row
        }
        size++
        if (size > buckets) work += splitNext()
        return work
    }

    fun remove(row: LearnedIntegerPropagator) {
        if (!row.directionRepresentative) {
            val previous = checkNotNull(row.samePrevious)
            previous.sameNext = row.sameNext
            row.sameNext?.samePrevious = previous
        } else {
            val bucket = bucketOf(row.row.directionHash)
            val successor = row.sameNext
            if (successor == null) unchain(bucket, row) else replace(bucket, row, successor)
        }
        row.directionRepresentative = false
        row.directionPrevious = null
        row.directionNext = null
        row.samePrevious = null
        row.sameNext = null
        size--
        if (size == 0) return clear()
        // Two merges per removal keep pace with removals, so the table shrinks with the rows.
        repeat(2) { if (2 * size < buckets) mergeLast() }
    }

    fun clear() {
        heads = emptyArray()
        tails = emptyArray()
        pages = 0
        level = 0
        split = 0
        size = 0
    }

    fun trim() {
        if (!trimsDirectory) return
        heads = heads.copyOf(neededPages)
        tails = tails.copyOf(neededPages)
    }

    private fun representative(bucket: Int, hash: Int): LearnedIntegerPropagator? {
        var group = head(bucket)
        while (group != null && group.row.directionHash != hash) group = group.directionNext
        return group
    }

    private fun bucketOf(hash: Int): Int {
        val mixed = mix(hash)
        val low = mixed and ((1 shl level) - 1)
        return if (low < split) mixed and ((2 shl level) - 1) else low
    }

    private fun splitNext(): Long {
        val source = split
        val target = source + (1 shl level)
        var work = ensureBucket(target)
        val wide = (2 shl level) - 1
        var group = head(source)
        setHead(source, null)
        setTail(source, null)
        split++
        if (split == 1 shl level) {
            level++
            split = 0
        }
        while (group != null) {
            work++
            val next = group.directionNext
            append(if (mix(group.row.directionHash) and wide == target) target else source, group)
            group = next
        }
        return work
    }

    private fun mergeLast() {
        if (split == 0) {
            level--
            split = 1 shl level
        }
        split--
        val source = split + (1 shl level)
        val moved = head(source)
        if (moved != null) {
            val tail = tail(split)
            if (tail == null) setHead(split, moved) else {
                tail.directionNext = moved
                moved.directionPrevious = tail
            }
            setTail(split, tail(source))
            setHead(source, null)
            setTail(source, null)
        }
        // The last bucket opening a page leaves that page without a live bucket.
        if (source and PAGE_MASK == 0) {
            val page = source ushr PAGE_SHIFT
            heads[page] = null
            tails[page] = null
            pages--
        }
    }

    private fun ensureBucket(index: Int): Long {
        val page = index ushr PAGE_SHIFT
        var work = 0L
        if (page >= heads.size) {
            work += heads.size * 3L + 1L
            val capacity = (heads.size * 2).coerceAtLeast(1)
            heads = heads.copyOf(capacity)
            tails = tails.copyOf(capacity)
        }
        if (heads[page] == null) {
            heads[page] = arrayOfNulls(PAGE_SIZE)
            tails[page] = arrayOfNulls(PAGE_SIZE)
            pages++
            work++
        }
        return work
    }

    private fun append(bucket: Int, group: LearnedIntegerPropagator) {
        val last = tail(bucket)
        group.directionNext = null
        group.directionPrevious = last
        if (last == null) setHead(bucket, group) else last.directionNext = group
        setTail(bucket, group)
    }

    private fun unchain(bucket: Int, group: LearnedIntegerPropagator) {
        val previous = group.directionPrevious
        val next = group.directionNext
        if (previous == null) setHead(bucket, next) else previous.directionNext = next
        if (next == null) setTail(bucket, previous) else next.directionPrevious = previous
    }

    // The successor takes the departing representative's place in the bucket chain.
    private fun replace(bucket: Int, group: LearnedIntegerPropagator, successor: LearnedIntegerPropagator) {
        val previous = group.directionPrevious
        val next = group.directionNext
        successor.directionRepresentative = true
        successor.samePrevious = null
        successor.directionPrevious = previous
        successor.directionNext = next
        if (previous == null) setHead(bucket, successor) else previous.directionNext = successor
        if (next == null) setTail(bucket, successor) else next.directionPrevious = successor
    }

    private fun mix(hash: Int): Int {
        val spread = hash * MIX
        return spread xor (spread ushr 16)
    }

    private fun head(bucket: Int) = checkNotNull(heads[bucket ushr PAGE_SHIFT])[bucket and PAGE_MASK]
    private fun tail(bucket: Int) = checkNotNull(tails[bucket ushr PAGE_SHIFT])[bucket and PAGE_MASK]
    private fun setHead(bucket: Int, row: LearnedIntegerPropagator?) {
        checkNotNull(heads[bucket ushr PAGE_SHIFT])[bucket and PAGE_MASK] = row
    }
    private fun setTail(bucket: Int, row: LearnedIntegerPropagator?) {
        checkNotNull(tails[bucket ushr PAGE_SHIFT])[bucket and PAGE_MASK] = row
    }

    private companion object {
        const val PAGE_SHIFT = 6
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
        const val MIX = -0x61c88647
    }
}
