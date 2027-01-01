package com.eignex.klause.solver.search

import com.eignex.klause.solver.search.FlatLearnedClauseStore.Companion.PERMANENT_SCAN_CANCELLED
import com.eignex.klause.solver.search.FlatLearnedClauseStore.Companion.PERMANENT_SCAN_NONE
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Root witnesses remove a clause. Higher levels on the rewind stack mark the first clause that
// can lose its witness on retraction. Trail stamps let whole surviving blocks skip the rescan.
internal class PermanentClauseScan(private val clauses: ClausePages) {
    private val ids = IntArrayList()
    private val witnesses = IntArrayList()
    private var nextClause = 0
    private var literalOffset = 2
    private var savedUnassigned = -1
    private var witnessLevel = -1
    private val rewindLevels = IntArrayList()
    private val rewindCursors = IntArrayList()
    private val blockMaxLevels = IntArrayList()
    private val blockStamps = LongArrayList()
    private var blockTrail: SearchTrail? = null

    val hasClauses: Boolean get() = ids.size > 0

    fun add(id: Int) {
        ids.add(id)
        witnesses.add(-1)
    }

    fun clear() {
        ids.clear()
        witnesses.clear()
        nextClause = 0
        resetLiteralScan()
        rewindLevels.clear()
        rewindCursors.clear()
        blockMaxLevels.clear()
        blockStamps.clear()
        blockTrail = null
    }

    fun retract(decisionLevel: Int) {
        var top = rewindLevels.size - 1
        while (top >= 0 && rewindLevels[top] > decisionLevel) {
            nextClause = rewindCursors[top]
            top--
        }
        rewindLevels.truncateTo(top + 1)
        rewindCursors.truncateTo(top + 1)
        resetLiteralScan()
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod")
    fun unassignedLiteral(
        trail: SearchTrail,
        meter: WorkMeter?,
        cancelled: () -> Boolean,
    ): Int {
        if (blockTrail !== trail) {
            blockMaxLevels.clear()
            blockStamps.clear()
            blockTrail = trail
        }
        val decisionLevel = trail.decisionLevel
        var scan = nextClause
        var cursor = scan
        var maxRewindLevel = if (rewindLevels.size > 0) rewindLevels[rewindLevels.size - 1] else -1
        var trackedBlock = -1
        var trackedBlockMax = 0
        var steps = 0
        var work = 0L

        while (scan < ids.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) {
                if (work > 0L) meter?.charge(work)
                nextClause = cursor
                return PERMANENT_SCAN_CANCELLED
            }
            if (scan == cursor && (scan and PERMANENT_WITNESS_BLOCK_MASK) == 0) {
                val block = scan ushr PERMANENT_WITNESS_BLOCK_SHIFT
                if (trackedBlock >= 0 && trackedBlockMax > 0) {
                    recordBlock(trackedBlock, trackedBlockMax, trail.levelStamp(trackedBlockMax))
                    trackedBlock = -1
                }
                val hasFullBlock = scan + PERMANENT_WITNESS_BLOCK_SIZE <= ids.size
                val blockLevel = if (hasFullBlock && literalOffset == 2) {
                    validBlockLevel(block, decisionLevel, trail)
                } else {
                    -1
                }
                if (blockLevel > 0) {
                    work++
                    if (blockLevel > maxRewindLevel) {
                        rewindLevels.add(blockLevel)
                        rewindCursors.add(cursor)
                        maxRewindLevel = blockLevel
                    }
                    cursor += PERMANENT_WITNESS_BLOCK_SIZE
                    scan = cursor
                    continue
                }
                if (hasFullBlock) {
                    trackedBlock = block
                    trackedBlockMax = 0
                }
            }
            work++
            val cached = witnesses[scan]
            val cachedLevel = if (cached >= 0) trail.trueLiteralLevel(cached) else -1
            val settledLevel = if (cachedLevel >= 0) {
                cachedLevel
            } else {
                when (val outcome = scanClause(scan, cursor, trail, meter, cancelled)) {
                    PERMANENT_CLAUSE_SATISFIED -> witnessLevel
                    PERMANENT_CLAUSE_FALSIFIED -> {
                        if (scan == cursor) resetLiteralScan()
                        trackedBlock = -1
                        scan++
                        continue
                    }
                    else -> {
                        if (work > 0L) meter?.charge(work)
                        nextClause = cursor
                        return outcome
                    }
                }
            }
            if (settledLevel == 0) {
                nextClause = cursor
                dropAt(scan)
                trackedBlock = -1
                continue
            }
            if (scan == cursor) {
                if (settledLevel > maxRewindLevel) {
                    rewindLevels.add(settledLevel)
                    rewindCursors.add(cursor)
                    maxRewindLevel = settledLevel
                }
                if (trackedBlock >= 0 && settledLevel > trackedBlockMax) trackedBlockMax = settledLevel
                cursor++
                if (literalOffset != 2) resetLiteralScan()
            }
            scan++
        }
        if (trackedBlock >= 0 && trackedBlockMax > 0 && scan == cursor &&
            (scan and PERMANENT_WITNESS_BLOCK_MASK) == 0
        ) {
            recordBlock(trackedBlock, trackedBlockMax, trail.levelStamp(trackedBlockMax))
        }
        if (work > 0L) meter?.charge(work)
        nextClause = cursor
        return PERMANENT_SCAN_NONE
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod")
    private fun scanClause(
        scan: Int,
        cursor: Int,
        trail: SearchTrail,
        meter: WorkMeter?,
        cancelled: () -> Boolean,
    ): Int {
        val id = ids[scan]
        val clause = clauses.pageFor(id)
        val slot = id and ClausePages.PAGE_MASK
        val literals = clause.slab
        val start = clause.offsets[slot]
        val dense = trail.denseLevelAndValueOrNull()
        val l0 = literals[start]
        val t0 = if (dense != null) denseLiteralTruth(dense, l0) else trail.literalTruth(l0)
        if (t0 == 1) return satisfy(scan, l0, trail.levelOf(l0))
        val l1 = literals[start + 1]
        val t1 = if (dense != null) denseLiteralTruth(dense, l1) else trail.literalTruth(l1)
        if (t1 == 1) return satisfy(scan, l1, trail.levelOf(l1))
        val length = clause.lengths[slot]
        val end = start + length
        var resuming = scan == cursor && literalOffset > 2
        if (resuming && savedUnassigned >= 0) {
            when (trail.literalTruth(savedUnassigned)) {
                1 -> return satisfy(scan, savedUnassigned, trail.levelOf(savedUnassigned))
                0 -> {
                    resetLiteralScan()
                    resuming = false
                }
            }
        }
        var unassigned = when {
            resuming -> savedUnassigned
            t0 < 0 -> l0
            t1 < 0 -> l1
            else -> -1
        }
        val startOffset = if (resuming && literalOffset < length) literalOffset else 2
        var innerSteps = 1
        var innerWork = 0L
        for (pos in start + startOffset until end) {
            if ((innerSteps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) {
                if (innerWork > 0L) meter?.charge(innerWork)
                if (scan == cursor) {
                    literalOffset = pos - start
                    savedUnassigned = unassigned
                }
                return PERMANENT_SCAN_CANCELLED
            }
            innerWork++
            val lit = literals[pos]
            val truth = if (dense != null) denseLiteralTruth(dense, lit) else trail.literalTruth(lit)
            if (truth < 0) {
                if (unassigned < 0) unassigned = lit
            } else if (truth == 1) {
                meter?.charge(innerWork)
                return satisfy(scan, lit, trail.levelOf(lit))
            }
        }
        if (innerWork > 0L) meter?.charge(innerWork)
        if (unassigned >= 0) {
            if (scan == cursor) resetLiteralScan()
            return unassigned
        }
        return PERMANENT_CLAUSE_FALSIFIED
    }

    private fun satisfy(scan: Int, literal: Int, level: Int): Int {
        if (level > 0) witnesses[scan] = literal
        witnessLevel = level
        return PERMANENT_CLAUSE_SATISFIED
    }

    private fun validBlockLevel(block: Int, decisionLevel: Int, trail: SearchTrail): Int {
        if (block >= blockStamps.size) return -1
        val stamp = blockStamps[block]
        if (stamp == 0L) return -1
        val blockLevel = blockMaxLevels[block]
        if (blockLevel <= decisionLevel && trail.levelStamp(blockLevel) == stamp) return blockLevel
        blockStamps[block] = 0L
        return -1
    }

    private fun recordBlock(block: Int, maxLevel: Int, stamp: Long) {
        while (blockStamps.size <= block) {
            blockMaxLevels.add(0)
            blockStamps.add(0L)
        }
        blockMaxLevels[block] = maxLevel
        blockStamps[block] = stamp
    }

    private fun invalidateBlock(block: Int) {
        if (block < blockStamps.size) blockStamps[block] = 0L
    }

    private fun dropAt(scan: Int) {
        val last = ids.size - 1
        if (scan != last) {
            ids[scan] = ids[last]
            witnesses[scan] = witnesses[last]
        }
        ids.truncateTo(last)
        witnesses.truncateTo(last)
        invalidateBlock(scan ushr PERMANENT_WITNESS_BLOCK_SHIFT)
        invalidateBlock(last ushr PERMANENT_WITNESS_BLOCK_SHIFT)
        if (scan == nextClause) resetLiteralScan()
    }

    fun watchMoved(clause: Int) {
        if (nextClause < ids.size && ids[nextClause] == clause) resetLiteralScan()
    }

    private fun resetLiteralScan() {
        literalOffset = 2
        savedUnassigned = -1
    }

    private companion object {
        const val PERMANENT_CLAUSE_SATISFIED = -2
        const val PERMANENT_CLAUSE_FALSIFIED = -3
        const val PERMANENT_WITNESS_BLOCK_SIZE = 1 shl PERMANENT_WITNESS_BLOCK_SHIFT
        const val PERMANENT_WITNESS_BLOCK_MASK = PERMANENT_WITNESS_BLOCK_SIZE - 1
    }
}
