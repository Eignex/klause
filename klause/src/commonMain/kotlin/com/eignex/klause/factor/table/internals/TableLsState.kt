package com.eignex.klause.factor.table.internals

// Distance buckets retain the exact minimum without a row scan after every coordinate edit.
// Restoration through indexed edits can change bucket order, so repair ties use row order.
internal class TableLsState(val dist: IntArray, arity: Int, indexedAliases: Boolean = false) {
    private val heads = IntArray(arity + 1) { -1 }
    private val next = IntArray(dist.size) { -1 }
    private val previous = IntArray(dist.size) { -1 }
    private val counts = IntArray(arity + 1)
    private val probeCounts = IntArray(arity + 1)
    private val aliases = if (indexedAliases) AliasChanges(dist.size) else null
    private var probeBest = arity
    private var minimum = arity
    val minDist: Int get() = minimum

    init {
        for (row in dist.indices.reversed()) {
            link(row, dist[row])
            minimum = minOf(minimum, dist[row])
        }
    }

    fun setDistance(row: Int, distance: Int) {
        val old = dist[row]
        if (old == distance) return
        val after = next[row]
        if (heads[old] == row) {
            heads[old] = after
        } else {
            val before = previous[row]
            next[before] = after
            if (after >= 0) previous[after] = before
        }
        counts[old]--
        dist[row] = distance
        link(row, distance)
        minimum = minOf(minimum, distance)
        // The moved row bounds the gap when it leaves the last occupied minimum.
        while (counts[minimum] == 0) minimum++
    }

    inline fun rescan(commit: Boolean, distance: (Int) -> Int): Int {
        // A full pass can relink rows directly when clearing the buckets costs at most one visit per row.
        val rebuild = commit && heads.size <= dist.size
        if (rebuild) {
            heads.fill(-1)
            counts.fill(0)
        }
        var best = heads.lastIndex
        for (row in dist.indices) {
            val d = distance(row)
            if (rebuild) {
                dist[row] = d
                link(row, d)
            } else if (commit) {
                setDistance(row, d)
            }
            if (d < best) best = d
        }
        if (rebuild) minimum = best
        return best
    }

    fun beginProbe(columnCount: Int, poll: () -> Unit) {
        // A closest row can lose at most one match per edited column. Only unchanged rows below
        // that bound can beat it. Keep their counts separate from the best changed row.
        probeBest = minDist + minOf(columnCount, heads.lastIndex - minDist)
        for (d in minDist until probeBest) {
            poll()
            probeCounts[d] = counts[d]
        }
        aliases?.size = 0
    }

    // Only the active prefix owns positions. Dropping it also discards a partially scored probe.
    private class AliasChanges(count: Int) {
        val rows = IntArray(count)
        val positions = IntArray(count)
        val deltas = IntArray(count)
        var size = 0
    }

    fun addAliasChange(row: Int, delta: Int) {
        val changes = checkNotNull(aliases)
        val position = changes.positions[row]
        if (position < changes.size && changes.rows[position] == row) {
            changes.deltas[position] += delta
        } else {
            changes.positions[row] = changes.size
            changes.rows[changes.size] = row
            changes.deltas[changes.size++] = delta
        }
    }

    fun scoreProbeRow(row: Int, delta: Int) {
        val old = dist[row]
        if (old < probeBest) probeCounts[old]--
        probeBest = minOf(probeBest, old + delta)
    }

    fun probeMinimum(poll: () -> Unit): Int {
        if (aliases != null) {
            for (i in 0 until aliases.size) {
                poll()
                scoreProbeRow(aliases.rows[i], aliases.deltas[i])
            }
        }
        for (d in minDist until probeBest) {
            poll()
            if (probeCounts[d] > 0) return d
        }
        return probeBest
    }

    fun closestRows(poll: () -> Unit = {}): IntArray {
        val result = IntArray(minOf(2, dist.size))
        var size = 0
        for (distance in minDist..heads.lastIndex) {
            var row = heads[distance]
            if (row < 0) {
                poll()
                continue
            }
            var first = -1
            var second = -1
            while (row >= 0) {
                poll()
                if (first < 0 || row < first) {
                    second = first
                    first = row
                } else if (second < 0 || row < second) {
                    second = row
                }
                row = next[row]
            }
            result[size++] = first
            if (size < result.size && second >= 0) result[size++] = second
            if (size == result.size) break
        }
        return result
    }

    // Only non-head rows need a predecessor. Prepending sets it on the displaced head.
    @Suppress("NOTHING_TO_INLINE") // A committed rescan links every tuple in its inner loop.
    private inline fun link(row: Int, distance: Int) {
        val head = heads[distance]
        next[row] = head
        if (head >= 0) previous[head] = row
        heads[distance] = row
        counts[distance]++
    }
}
