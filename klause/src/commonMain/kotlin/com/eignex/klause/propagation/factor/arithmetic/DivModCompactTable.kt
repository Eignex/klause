package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.DIV_MOD_PLUS_SCAN_RATIO
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

private const val CT_IDLE = 0
private const val CT_INIT_KILL = 1
private const val CT_DELTA = 2
private const val CT_PRUNE = 3

private const val STEP_START = 0
private const val STEP_PLUS_BUILD = 1
private const val STEP_PLUS_INTERSECT = 2
private const val STEP_MINUS_LOW = 3
private const val STEP_MINUS_HIGH = 4
private const val STEP_MINUS_INT = 5
private const val STEP_SCAN_COL = 6
private const val STEP_COL0_RANGE = 7
private const val STEP_MINUS_HOLES = 8

private const val PRUNE_MODE_NONE = 0
private const val PRUNE_MODE_LIVE = 1
private const val PRUNE_MODE_KILLED = 2
private const val PRUNE_MODE_WATCH = 3
private const val PRUNE_MODE_SCAN = 4

private const val PRUNE_SCAN_RESIDUES = 0
private const val PRUNE_APPLY = 1
private const val PRUNE_UNINDEXED = 2

// Reversible Compact-Table support maintainer for cached DivMod tables (at most DIV_MOD_MAX_PAIRS tuples).
// Stores live tuples in a <=64-word bitset ordered by column 0 (dividend), maintains per-(column, word)
// residue watch lists, and picks the cheapest pruning pass among watched words, killed tuples, live tuples,
// or column residue scans.
internal class DivModCompactTable(
    private val roles: IntArray,
    private val variables: IntArray,
    maxTuples: Int,
) {
    private val numCols = variables.size
    private val roleOfCol = IntArray(numCols) { col -> roles.indexOf(variables[col]) }
    private val roleScratch = LongArray(roles.size)

    // Populated during DivModSupports.ensureBuilt, then compacted in ensureIndexed.
    private val valToId = Array(numCols) { MutableLongIntMap() }
    private var colValValues: Array<LongArrayList>? = Array(numCols) { LongArrayList() }
    private var colLastWord: Array<IntArrayList>? = Array(numCols) { IntArrayList() }
    private var colWordPairs: Array<IntArrayList>? = Array(numCols) { IntArrayList() }
    private var col0StartList: IntArrayList? = IntArrayList()
    private var col0EndList: IntArrayList? = IntArrayList()
    private val colMinVal = LongArray(numCols) { Long.MAX_VALUE }
    private val colMaxVal = LongArray(numCols) { Long.MIN_VALUE }
    private val tupleValId = IntArray(maxTuples * numCols)
    var tupleCount: Int = 0
        private set

    private var indexed = false
    private var indexStarted = false
    private var indexTuple = 0
    private val colValStart = IntArray(numCols + 1)
    private var col0TupleStart = IntArray(0)
    private var col0TupleEnd = IntArray(0)
    private var colOfVid = IntArray(0)
    private var valValue = LongArray(0)
    private var valWordOffsets = IntArray(0)
    private var valWordIdx = IntArray(0)
    private var valWordMask = LongArray(0)
    private var valWordsMask = LongArray(0)
    private var residuePair = IntArray(0)
    private var watchHead = IntArray(0)
    private var watchSize = IntArray(0)
    private var watchPrev = IntArray(0)
    private var watchNext = IntArray(0)
    private var writeCursor = IntArray(0)
    private var wordCount = 0

    // Reversible state restored by tableTrail on state.undoTo.
    private var tupleAlive = LongArray(0)
    private var activeWordsMask = 0L
    private var synced = false
    private val syncedDomains = arrayOfNulls<IntDomain>(numCols)
    private val syncedHoleCount = IntArray(numCols)
    private val syncedRootHoleCount = IntArray(numCols)
    private val syncedSurvivor = arrayOfNulls<Any>(numCols)
    private val colHasUnindexed = BooleanArray(numCols)

    // Retained across non-undo pauses so an intervening propagator cannot hide tuples killed before the pause.
    private var pendingDirtyWords = 0L
    private var pendingOnlyChangedCol = -1
    private var killedBits = LongArray(0)
    private var killedWordsMask = 0L

    // Undo frames pushed onto state.undo.revTrail, stored flat to avoid per-fire heap array copies.
    private val undoSynced = IntArrayList()
    private val undoActiveMask = LongArrayList()
    private val undoAliveFlat = LongArrayList()
    private val undoDomainsFlat = ArrayList<IntDomain?>()
    private val undoHoleCountsFlat = IntArrayList()
    private val undoRootHoleCountsFlat = IntArrayList()
    private val undoSurvivorsFlat = ArrayList<Any?>()
    private val tableTrail = object : Trailed {
        override fun restore() {
            restoreFrame()
        }
    }

    // Scratch buffers and resumable cursor state across finite work grants.
    private var scratchMask = LongArray(0)
    private var markStamp = IntArray(0)
    private var markGen = 0
    private val pruneColActive = BooleanArray(numCols)
    private val colBuf = Array(numCols) { LongArrayList() }
    private val colMin = LongArray(numCols)
    private val colMax = LongArray(numCols)
    private val toExclude = LongArrayList()

    private var filterPhase = CT_IDLE
    private var filterUndoSize = 0
    private var filterPropagations = 0L
    private var filterLevel = 0
    private val filterDomains = arrayOfNulls<IntDomain>(numCols)
    private var filterReasonReady = false
    private var filterReason: IntArray? = null
    private var filterFactorId = -1

    private var colIdx = 0
    private var colStep = STEP_START
    private var cursorVal = 0L
    private var cursorVid = 0
    private var holeCursor = 0
    private var holeEnd = 0
    private var removedSoFar = 0L
    private var targetRemoved = 0L

    private var pruneMode = PRUNE_MODE_NONE
    private var pruneCollectDone = false
    private var tupleWordMask = 0L
    private var tupleBits = 0L
    private var tupleWord = 0
    private var watchCol = 0
    private var watchCursor = -1
    private var pruneCol = 0
    private var pruneSubPhase = PRUNE_SCAN_RESIDUES
    private var pruneScanDomain = false
    private var pruneDomStarted = false
    private var pruneDomVal = 0L
    private var pruneVid = 0
    private var pruneMin = Long.MAX_VALUE
    private var pruneMax = Long.MIN_VALUE
    private var pruneSupportedCount = 0
    private var pruneExcludeStarted = false
    private var pruneExcludeNext = 0L

    fun recordTuple(av: Long, bv: Long?, quotient: Long, remainder: Long) {
        roleScratch[0] = av
        if (bv != null) roleScratch[1] = bv
        roleScratch[roles.size - 2] = quotient
        roleScratch[roles.size - 1] = remainder
        if (variables.size != roles.size) {
            for (role in roles.indices) {
                for (previous in 0 until role) {
                    if (roles[previous] == roles[role] && roleScratch[previous] != roleScratch[role]) return
                }
            }
        }
        val t = tupleCount++
        val w = t ushr 6
        val base = t * numCols
        val values = checkNotNull(colValValues)
        val lastWords = checkNotNull(colLastWord)
        val pairs = checkNotNull(colWordPairs)
        val c0Starts = checkNotNull(col0StartList)
        val c0Ends = checkNotNull(col0EndList)
        for (c in 0 until numCols) {
            val v = roleScratch[roleOfCol[c]]
            val map = valToId[c]
            var localId = map.getOrDefault(v, -1)
            if (localId < 0) {
                localId = values[c].size
                map.put(v, localId)
                values[c].add(v)
                lastWords[c].add(w)
                pairs[c].add(1)
                if (c == 0) {
                    c0Starts.add(t)
                    c0Ends.add(t + 1)
                }
                if (v < colMinVal[c]) colMinVal[c] = v
                if (v > colMaxVal[c]) colMaxVal[c] = v
            } else {
                if (c == 0) c0Ends[localId] = t + 1
                if (lastWords[c][localId] != w) {
                    lastWords[c][localId] = w
                    pairs[c][localId] = pairs[c][localId] + 1
                }
            }
            tupleValId[base + c] = localId
        }
    }

    fun ensureIndexed(state: PropagationState) {
        if (indexed) return
        if (tupleCount == 0) {
            releaseBuildBuffers()
            indexed = true
            return
        }
        if (!indexStarted) {
            prepareIndexArrays()
            indexStarted = true
        }
        while (indexTuple < tupleCount) {
            state.checkFiniteWork()
            val t = indexTuple++
            val w = t ushr 6
            val bit = 1L shl (t and 63)
            val base = t * numCols
            for (c in 0 until numCols) {
                val vid = colValStart[c] + tupleValId[base + c]
                tupleValId[base + c] = vid
                val prevPos = writeCursor[vid] - 1
                if (prevPos >= valWordOffsets[vid] && valWordIdx[prevPos] == w) {
                    valWordMask[prevPos] = valWordMask[prevPos] or bit
                } else {
                    val pos = writeCursor[vid]++
                    valWordIdx[pos] = w
                    valWordMask[pos] = bit
                    valWordsMask[vid] = valWordsMask[vid] or (1L shl w)
                }
            }
        }
        finishIndexSetup()
    }

    private fun prepareIndexArrays() {
        val values = checkNotNull(colValValues)
        val pairs = checkNotNull(colWordPairs)
        col0TupleStart = checkNotNull(col0StartList).toIntArray()
        col0TupleEnd = checkNotNull(col0EndList).toIntArray()
        var offset = 0
        for (c in 0 until numCols) {
            colValStart[c] = offset
            offset += values[c].size
        }
        colValStart[numCols] = offset
        val totalVals = offset
        colOfVid = IntArray(totalVals)
        valValue = LongArray(totalVals)
        valWordOffsets = IntArray(totalVals + 1)
        var pairOffset = 0
        for (c in 0 until numCols) {
            val base = colValStart[c]
            val cValues = values[c]
            val cPairs = pairs[c]
            for (i in 0 until cValues.size) {
                val vid = base + i
                colOfVid[vid] = c
                valValue[vid] = cValues[i]
                valWordOffsets[vid] = pairOffset
                pairOffset += cPairs[i]
            }
        }
        valWordOffsets[totalVals] = pairOffset
        valWordIdx = IntArray(pairOffset)
        valWordMask = LongArray(pairOffset)
        valWordsMask = LongArray(totalVals)
        residuePair = IntArray(totalVals)
        markStamp = IntArray(totalVals)
        writeCursor = valWordOffsets.copyOf(totalVals)
        releaseBuildBuffers()
    }

    private fun finishIndexSetup() {
        wordCount = (tupleCount + 63) ushr 6
        tupleAlive = LongArray(wordCount) { fullWord(it) }
        activeWordsMask = if (wordCount == 64) -1L else (1L shl wordCount) - 1L
        killedBits = LongArray(wordCount)
        scratchMask = LongArray(wordCount)
        val totalVals = valValue.size
        val bucketCount = numCols * wordCount
        watchHead = IntArray(bucketCount) { -1 }
        watchSize = IntArray(bucketCount)
        watchPrev = IntArray(totalVals) { -1 }
        watchNext = IntArray(totalVals) { -1 }
        // Place each value's initial watch at its midpoint word so endpoint narrowings skip interior-watching columns.
        for (vid in 0 until totalVals) {
            val pStart = valWordOffsets[vid]
            val span = valWordOffsets[vid + 1] - pStart
            val r = pStart + (span ushr 1)
            residuePair[vid] = r
            val bucket = watchBucket(colOfVid[vid], valWordIdx[r])
            val head = watchHead[bucket]
            watchNext[vid] = head
            if (head >= 0) watchPrev[head] = vid
            watchHead[bucket] = vid
            watchSize[bucket]++
        }
        writeCursor = IntArray(0)
        indexed = true
    }

    private fun watchBucket(col: Int, w: Int): Int = col * wordCount + w

    private fun fullWord(w: Int): Long {
        val remaining = tupleCount - (w shl 6)
        return if (remaining >= 64) -1L else (1L shl remaining) - 1L
    }

    private fun releaseBuildBuffers() {
        colValValues = null
        colLastWord = null
        colWordPairs = null
        col0StartList = null
        col0EndList = null
    }

    fun propagate(state: PropagationState, factorId: Int, priorReason: IntArray?, limit: Int): Boolean {
        ensureIndexed(state)
        if (tupleCount == 0) return false
        if (synced && filterPhase == CT_IDLE && domainsUnchanged(state)) return true
        val resuming = canResume(state)
        if (!resuming) {
            if (synced && anyDomainWidened(state)) resetSyncedState()
            if (state.undoLogging) logUndoFrame(state)
            beginFilter(factorId, priorReason)
        }
        return try {
            val ok = runFilter(state, limit)
            clearCursor()
            ok
        } catch (stop: FinitePropagationInterrupted) {
            park(state)
            throw stop
        }
    }

    private fun domainsUnchanged(state: PropagationState): Boolean {
        for (c in 0 until numCols) {
            if (state.intDomains[variables[c]] !== syncedDomains[c]) return false
        }
        return true
    }

    private fun anyDomainWidened(state: PropagationState): Boolean {
        for (c in 0 until numCols) {
            val prev = syncedDomains[c] ?: return true
            val curr = state.intDomains[variables[c]]
            if (curr !== prev && (curr.min < prev.min || curr.max > prev.max || curr.valueCount > prev.valueCount)) {
                return true
            }
        }
        return false
    }

    private fun resetSyncedState() {
        for (w in 0 until wordCount) tupleAlive[w] = fullWord(w)
        activeWordsMask = if (wordCount == 64) -1L else (1L shl wordCount) - 1L
        synced = false
        syncedDomains.fill(null)
        syncedHoleCount.fill(0)
        syncedRootHoleCount.fill(0)
        syncedSurvivor.fill(null)
        colHasUnindexed.fill(false)
        pendingDirtyWords = 0L
        pendingOnlyChangedCol = -2
        clearKilledBits()
        for (vid in valValue.indices) {
            val bucket = watchBucket(colOfVid[vid], valWordIdx[residuePair[vid]])
            if (watchPrev[vid] < 0 && watchHead[bucket] != vid) {
                val head = watchHead[bucket]
                watchNext[vid] = head
                if (head >= 0) watchPrev[head] = vid
                watchHead[bucket] = vid
                watchSize[bucket]++
            }
        }
    }

    private fun clearKilledBits() {
        var mask = killedWordsMask
        while (mask != 0L) {
            val w = mask.countTrailingZeroBits()
            killedBits[w] = 0L
            mask = mask and (mask - 1L)
        }
        killedWordsMask = 0L
    }

    private fun canResume(state: PropagationState): Boolean =
        filterPhase != CT_IDLE &&
            state.undo.size == filterUndoSize &&
            state.propagations == filterPropagations &&
            state.currentLevel == filterLevel &&
            variables.indices.all { state.intDomains[variables[it]] === filterDomains[it] }

    private fun beginFilter(factorId: Int, priorReason: IntArray?) {
        filterFactorId = factorId
        filterReason = priorReason
        filterReasonReady = priorReason != null
        colIdx = 0
        colStep = STEP_START
        pruneMode = PRUNE_MODE_NONE
        pruneCollectDone = false
        watchCol = 0
        watchCursor = -1
        if (!synced) {
            filterPhase = CT_INIT_KILL
            pendingOnlyChangedCol = -2
        } else {
            filterPhase = CT_DELTA
            pendingOnlyChangedCol = if (pendingDirtyWords != 0L) -2 else -1
        }
    }

    private fun runFilter(state: PropagationState, limit: Int): Boolean {
        if (filterPhase == CT_INIT_KILL) {
            if (!runInitialKill(state)) return false
            filterPhase = CT_PRUNE
            pruneMode = PRUNE_MODE_NONE
        }
        if (filterPhase == CT_DELTA) {
            if (!runDelta(state)) return false
            if (pendingDirtyWords == 0L) {
                completeSync(state)
                return true
            }
            filterPhase = CT_PRUNE
            pruneMode = PRUNE_MODE_NONE
        }
        if (!runPrune(state, limit)) return false
        completeSync(state)
        return true
    }

    private fun completeSync(state: PropagationState) {
        synced = true
        val bh = state.boundHistory
        for (c in 0 until numCols) {
            val v = variables[c]
            syncedDomains[c] = state.intDomains[v]
            syncedHoleCount[c] = bh.holeCount(v)
            syncedRootHoleCount[c] = bh.rootHoleCount(v)
            syncedSurvivor[c] = bh.latestSurvivorRestriction(v)
        }
        pendingDirtyWords = 0L
        pendingOnlyChangedCol = -1
        clearKilledBits()
    }

    private fun runInitialKill(state: PropagationState): Boolean {
        if (colIdx == 0 && colStep == STEP_START) {
            for (c in 0 until numCols) {
                val dom = state.intDomains[variables[c]]
                if (dom.min > colMaxVal[c] || dom.max < colMinVal[c]) return false
            }
        }
        while (colIdx < numCols) {
            val dom = state.intDomains[variables[colIdx]]
            val start = colValStart[colIdx]
            val end = colValStart[colIdx + 1]
            val colValues = end - start
            val allCovered = dom.min <= colMinVal[colIdx] && dom.max >= colMaxVal[colIdx] && dom.holeCount == 0L
            if (!allCovered) {
                if (colStep == STEP_START) {
                    if (colIdx == 0 && dom.holeCount == 0L) {
                        colStep = STEP_COL0_RANGE
                    } else if (dom.valueCount < (colValues / DIV_MOD_PLUS_SCAN_RATIO).toLong()) {
                        startPlus(dom)
                    } else {
                        cursorVid = start
                        colStep = STEP_SCAN_COL
                    }
                }
                val ok = when (colStep) {
                    STEP_COL0_RANGE -> runCol0RangeClear(state, dom, null)
                    STEP_SCAN_COL -> runScanCol(state, colIdx, dom)
                    else -> runPlus(state, colIdx, dom)
                }
                if (!ok) return false
            }
            colIdx++
            colStep = STEP_START
        }
        return activeWordsMask != 0L
    }

    private fun runDelta(state: PropagationState): Boolean {
        while (colIdx < numCols) {
            val prev = checkNotNull(syncedDomains[colIdx])
            val curr = state.intDomains[variables[colIdx]]
            if (curr !== prev) {
                if (colStep == STEP_START) {
                    pendingOnlyChangedCol = when (pendingOnlyChangedCol) {
                        -1 -> colIdx
                        colIdx -> colIdx
                        else -> -2
                    }
                    chooseDeltaStrategy(state, colIdx, prev, curr)
                }
                val ok = when (colStep) {
                    STEP_COL0_RANGE -> runCol0RangeClear(state, curr, prev)
                    STEP_SCAN_COL -> runScanCol(state, colIdx, curr)
                    STEP_PLUS_BUILD, STEP_PLUS_INTERSECT -> runPlus(state, colIdx, curr)
                    STEP_MINUS_HOLES -> runMinusHoles(state, colIdx, curr)
                    STEP_MINUS_LOW, STEP_MINUS_HIGH, STEP_MINUS_INT -> runMinus(state, colIdx, prev, curr)
                    else -> true
                }
                if (!ok) return false
            }
            colIdx++
            colStep = STEP_START
        }
        return activeWordsMask != 0L
    }

    private fun canUseHoleHistory(state: PropagationState, col: Int): Boolean {
        if (!state.undoLogging) return false
        val v = variables[col]
        val bh = state.boundHistory
        return syncedRootHoleCount[col] == bh.rootHoleCount(v) &&
            syncedSurvivor[col] === bh.latestSurvivorRestriction(v) &&
            syncedHoleCount[col] <= bh.holeCount(v)
    }

    private fun chooseDeltaStrategy(state: PropagationState, col: Int, prev: IntDomain, curr: IntDomain) {
        val colValues = (colValStart[col + 1] - colValStart[col]).toLong()
        if (col == 0 && (prev.min < curr.min || prev.max > curr.max) && !colHasUnindexed[0]) {
            colStep = STEP_COL0_RANGE
            return
        }
        // Wide, unindexed, or saturated domains cannot be diffed safely via valueCount or prev-domain walks.
        if (colHasUnindexed[col] || prev.valueCount == Long.MAX_VALUE || curr.valueCount == Long.MAX_VALUE) {
            if (curr.valueCount < colValues) {
                startPlus(curr)
            } else {
                cursorVid = colValStart[col]
                colStep = STEP_SCAN_COL
            }
            return
        }
        val removed = prev.valueCount - curr.valueCount
        if (removed <= 0L) {
            colStep = STEP_START
            return
        }
        if (curr.valueCount < removed) {
            startPlus(curr)
            return
        }
        removedSoFar = 0L
        targetRemoved = removed
        colStep = when {
            prev.min < curr.min -> {
                cursorVal = prev.min
                STEP_MINUS_LOW
            }
            prev.max > curr.max -> {
                cursorVal = prev.max
                STEP_MINUS_HIGH
            }
            canUseHoleHistory(state, col) &&
                (state.boundHistory.holeCount(variables[col]) - syncedHoleCount[col]).toLong() >= removed -> {
                holeCursor = syncedHoleCount[col]
                holeEnd = state.boundHistory.holeCount(variables[col])
                STEP_MINUS_HOLES
            }
            else -> {
                cursorVal = prev.higher(curr.min)
                STEP_MINUS_INT
            }
        }
    }

    // Column 0 (dividend) tuples are ordered monotonically by value, so endpoint tightenings clear contiguous
    // prefix/suffix bit ranges in one pass over the <=64-word bitset.
    private fun runCol0RangeClear(state: PropagationState, curr: IntDomain, prev: IntDomain?): Boolean {
        state.checkFiniteWork()
        val col0Count = colValStart[1]
        val loId = lowerBoundCol0(curr.min, col0Count)
        if (loId >= col0Count) return clearTupleRange(0, tupleCount)
        val hiId = upperBoundCol0(curr.max, col0Count)
        if (hiId <= loId) return clearTupleRange(0, tupleCount)
        val keepStart = col0TupleStart[loId]
        val keepEnd = col0TupleEnd[hiId - 1]
        if (keepStart > 0 && !clearTupleRange(0, keepStart)) return false
        if (keepEnd < tupleCount && !clearTupleRange(keepEnd, tupleCount)) return false
        if (curr.holeCount == 0L || prev == null) return activeWordsMask != 0L
        if (canUseHoleHistory(state, 0)) {
            val startH = syncedHoleCount[0]
            val endH = state.boundHistory.holeCount(variables[0])
            if (startH == endH) return activeWordsMask != 0L
            if ((endH - startH).toLong() < curr.valueCount) {
                holeCursor = startH
                holeEnd = endH
                colStep = STEP_MINUS_HOLES
                return runMinusHoles(state, 0, curr)
            }
        }
        // Interior holes remain in curr; switch to the cheaper of domain-side union or interior delta.
        val survivingSpan = (hiId - loId).toLong()
        if (curr.valueCount < survivingSpan) {
            startPlus(curr)
            return runPlus(state, 0, curr)
        }
        removedSoFar = 0L
        targetRemoved = Long.MAX_VALUE
        cursorVal = if (curr.min < prev.max) prev.higher(curr.min) else curr.max
        colStep = STEP_MINUS_INT
        return runMinus(state, 0, prev, curr)
    }

    private fun runMinusHoles(state: PropagationState, col: Int, curr: IntDomain): Boolean {
        val v = variables[col]
        val bh = state.boundHistory
        while (holeCursor < holeEnd) {
            state.checkFiniteWork()
            val value = bh.holeValueAt(v, holeCursor++)
            if (value in curr.min..curr.max && !clearValue(col, value)) return false
        }
        return activeWordsMask != 0L
    }

    private fun lowerBoundCol0(target: Long, count: Int): Int {
        var lo = 0
        var hi = count
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (valValue[mid] < target) lo = mid + 1 else hi = mid
        }
        return lo
    }

    private fun upperBoundCol0(target: Long, count: Int): Int {
        var lo = 0
        var hi = count
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (valValue[mid] <= target) lo = mid + 1 else hi = mid
        }
        return lo
    }

    private fun clearTupleRange(fromTuple: Int, toTuple: Int): Boolean {
        if (fromTuple >= toTuple) return activeWordsMask != 0L
        val firstW = fromTuple ushr 6
        val lastW = (toTuple - 1) ushr 6
        for (w in firstW..lastW) {
            val oldW = tupleAlive[w]
            if (oldW == 0L) continue
            val loBit = if (w == firstW) fromTuple and 63 else 0
            val hiBit = if (w == lastW) (toTuple - 1) and 63 else 63
            val clearMask = if (loBit == 0 && hiBit == 63) {
                -1L
            } else {
                val width = hiBit - loBit + 1
                ((1L shl width) - 1L) shl loBit
            }
            val newW = oldW and clearMask.inv()
            if (newW != oldW && !recordWordUpdate(w, 1L shl w, oldW, newW)) return false
        }
        return activeWordsMask != 0L
    }

    private fun startPlus(dom: IntDomain) {
        var mask = activeWordsMask
        while (mask != 0L) {
            val w = mask.countTrailingZeroBits()
            scratchMask[w] = 0L
            mask = mask and (mask - 1L)
        }
        cursorVal = dom.min
        colStep = STEP_PLUS_BUILD
    }

    private fun runPlus(state: PropagationState, col: Int, dom: IntDomain): Boolean {
        if (colStep == STEP_PLUS_BUILD) {
            val map = valToId[col]
            val start = colValStart[col]
            while (true) {
                val v = cursorVal
                state.checkFiniteWork()
                val localId = map.getOrDefault(v, -1)
                if (localId >= 0) orVidWords(start + localId)
                if (v == dom.max) break
                cursorVal = dom.higher(v)
            }
            colStep = STEP_PLUS_INTERSECT
        }
        state.checkFiniteWork()
        var mask = activeWordsMask
        while (mask != 0L) {
            val bit = mask and -mask
            val w = bit.countTrailingZeroBits()
            mask = mask and bit.inv()
            val oldW = tupleAlive[w]
            val newW = oldW and scratchMask[w]
            if (newW != oldW && !recordWordUpdate(w, bit, oldW, newW)) return false
        }
        return activeWordsMask != 0L
    }

    private fun orVidWords(vid: Int) {
        var overlap = valWordsMask[vid] and activeWordsMask
        if (overlap == 0L) return
        val pStart = valWordOffsets[vid]
        val pEnd = valWordOffsets[vid + 1]
        if (pEnd - pStart == wordCount) {
            while (overlap != 0L) {
                val w = overlap.countTrailingZeroBits()
                overlap = overlap and (overlap - 1L)
                scratchMask[w] = scratchMask[w] or valWordMask[pStart + w]
            }
            return
        }
        for (p in pStart until pEnd) {
            val w = valWordIdx[p]
            if (((overlap ushr w) and 1L) != 0L) {
                scratchMask[w] = scratchMask[w] or valWordMask[p]
            }
        }
    }

    private fun runScanCol(state: PropagationState, col: Int, dom: IntDomain): Boolean {
        val end = colValStart[col + 1]
        while (cursorVid < end) {
            val vid = cursorVid
            state.checkFiniteWork()
            if (valValue[vid] !in dom && !clearVidWords(vid)) return false
            cursorVid = vid + 1
        }
        return activeWordsMask != 0L
    }

    private fun runMinus(state: PropagationState, col: Int, prev: IntDomain, curr: IntDomain): Boolean {
        if (colStep == STEP_MINUS_LOW) {
            while (cursorVal < curr.min) {
                state.checkFiniteWork()
                if (!clearValue(col, cursorVal)) return false
                removedSoFar++
                cursorVal = prev.higher(cursorVal)
            }
            colStep = when {
                prev.max > curr.max -> {
                    cursorVal = prev.max
                    STEP_MINUS_HIGH
                }
                removedSoFar < targetRemoved -> startInteriorMinus(state, col, prev, curr)
                else -> return activeWordsMask != 0L
            }
            if (colStep == STEP_MINUS_HOLES) return runMinusHoles(state, col, curr)
        }
        if (colStep == STEP_MINUS_HIGH) {
            while (cursorVal > curr.max) {
                state.checkFiniteWork()
                if (!clearValue(col, cursorVal)) return false
                removedSoFar++
                cursorVal = prev.lower(cursorVal)
            }
            if (removedSoFar >= targetRemoved) return activeWordsMask != 0L
            colStep = startInteriorMinus(state, col, prev, curr)
            if (colStep == STEP_MINUS_HOLES) return runMinusHoles(state, col, curr)
        }
        while (removedSoFar < targetRemoved && cursorVal < curr.max) {
            state.checkFiniteWork()
            if (cursorVal !in curr) {
                if (!clearValue(col, cursorVal)) return false
                removedSoFar++
            }
            cursorVal = prev.higher(cursorVal)
        }
        return activeWordsMask != 0L
    }

    private fun startInteriorMinus(state: PropagationState, col: Int, prev: IntDomain, curr: IntDomain): Int {
        val remaining = targetRemoved - removedSoFar
        if (canUseHoleHistory(state, col)) {
            val startH = syncedHoleCount[col]
            val endH = state.boundHistory.holeCount(variables[col])
            if ((endH - startH).toLong() >= remaining) {
                holeCursor = startH
                holeEnd = endH
                return STEP_MINUS_HOLES
            }
        }
        cursorVal = prev.higher(curr.min)
        return STEP_MINUS_INT
    }

    private fun clearValue(col: Int, value: Long): Boolean {
        val localId = valToId[col].getOrDefault(value, -1)
        return localId < 0 || clearVidWords(colValStart[col] + localId)
    }

    private fun clearVidWords(vid: Int): Boolean {
        var overlap = valWordsMask[vid] and activeWordsMask
        if (overlap == 0L) return true
        val pStart = valWordOffsets[vid]
        val pEnd = valWordOffsets[vid + 1]
        if (pEnd - pStart == wordCount) {
            while (overlap != 0L) {
                val bit = overlap and -overlap
                val w = bit.countTrailingZeroBits()
                overlap = overlap and bit.inv()
                val oldW = tupleAlive[w]
                val newW = oldW and valWordMask[pStart + w].inv()
                if (newW != oldW && !recordWordUpdate(w, bit, oldW, newW)) return false
            }
            return true
        }
        for (p in pStart until pEnd) {
            val w = valWordIdx[p]
            val oldW = tupleAlive[w]
            if (oldW != 0L) {
                val newW = oldW and valWordMask[p].inv()
                if (newW != oldW && !recordWordUpdate(w, 1L shl w, oldW, newW)) return false
            }
        }
        return true
    }

    private fun recordWordUpdate(w: Int, bit: Long, oldW: Long, newW: Long): Boolean {
        tupleAlive[w] = newW
        if (synced) {
            killedBits[w] = killedBits[w] or (oldW and newW.inv())
            killedWordsMask = killedWordsMask or bit
        }
        pendingDirtyWords = pendingDirtyWords or bit
        if (newW == 0L) {
            activeWordsMask = activeWordsMask and bit.inv()
            if (activeWordsMask == 0L) return false
        }
        return true
    }

    private fun countBits(words: LongArray, maskInit: Long): Int {
        var total = 0
        var mask = maskInit
        while (mask != 0L) {
            val w = mask.countTrailingZeroBits()
            total += words[w].countOneBits()
            mask = mask and (mask - 1L)
        }
        return total
    }

    private fun countColumnWatches(col: Int, maskInit: Long): Long {
        var total = 0L
        val base = col * wordCount
        var mask = maskInit
        while (mask != 0L) {
            val w = mask.countTrailingZeroBits()
            total += watchSize[base + w]
            mask = mask and (mask - 1L)
        }
        return total
    }

    private fun nextMarkGen(): Int {
        if (++markGen == 0) {
            markStamp.fill(0)
            markGen = 1
        }
        return markGen
    }

    private fun tightenCol0Endpoints(state: PropagationState): Boolean {
        val firstW = activeWordsMask.countTrailingZeroBits()
        val firstT = (firstW shl 6) + tupleAlive[firstW].countTrailingZeroBits()
        val lastW = 63 - activeWordsMask.countLeadingZeroBits()
        val lastT = (lastW shl 6) + (63 - tupleAlive[lastW].countLeadingZeroBits())
        val minA = valValue[tupleValId[firstT * numCols]]
        val maxA = valValue[tupleValId[lastT * numCols]]
        val v0 = variables[0]
        val d0 = state.intDomains[v0]
        if (minA <= d0.min && maxA >= d0.max) return true
        if (state.work >= state.workLimit) throw FinitePropagationInterrupted()
        val reason = ensureReason(state)
        return (minA <= d0.min || state.tightenIntMin(v0, minA, reason)) &&
            (maxA >= d0.max || state.tightenIntMax(v0, maxA, reason))
    }

    private fun initPruneMode(state: PropagationState): Boolean {
        if (activeWordsMask == 0L) return false
        if (!(synced && pendingOnlyChangedCol == 0 && !colHasUnindexed[0]) && !tightenCol0Endpoints(state)) {
            return false
        }
        var activeCols = 0
        var anyActiveUnindexed = false
        var scanCost = 0L
        var watchCost = 0L
        val canWatch = synced && pendingDirtyWords != 0L
        for (c in 0 until numCols) {
            val dom = state.intDomains[variables[c]]
            val skipSelf = synced && pendingOnlyChangedCol == c && !colHasUnindexed[c]
            var active = !dom.isFixed && !skipSelf
            if (active && canWatch && !colHasUnindexed[c]) {
                val colWatches = countColumnWatches(c, pendingDirtyWords)
                if (colWatches == 0L) active = false else watchCost += colWatches
            }
            pruneColActive[c] = active
            if (active) {
                activeCols++
                if (colHasUnindexed[c]) anyActiveUnindexed = true
                val colVals = (colValStart[c + 1] - colValStart[c]).toLong()
                scanCost += if (dom.valueCount < colVals) dom.valueCount else colVals
            } else if (!synced && dom.isFixed) {
                colHasUnindexed[c] = false
            }
        }
        if (activeCols == 0) {
            pruneMode = PRUNE_MODE_WATCH
            pruneCollectDone = true
            pruneCol = numCols
            return true
        }
        val liveTuples = countBits(tupleAlive, activeWordsMask).toLong()
        val canIncremental = canWatch && !anyActiveUnindexed
        val effectiveWatchCost = if (canIncremental) watchCost else Long.MAX_VALUE
        val killedTuples = if (canIncremental && killedWordsMask != 0L) {
            countBits(killedBits, killedWordsMask).toLong()
        } else {
            Long.MAX_VALUE
        }
        pruneCol = 0
        pruneCollectDone = false
        watchCol = 0
        watchCursor = -1
        for (c in 0 until numCols) colBuf[c].clear()
        when {
            effectiveWatchCost <= killedTuples && effectiveWatchCost <= liveTuples && effectiveWatchCost < scanCost -> {
                pruneMode = PRUNE_MODE_WATCH
                tupleWordMask = 0L
            }
            killedTuples <= liveTuples && killedTuples < scanCost -> {
                pruneMode = PRUNE_MODE_KILLED
                nextMarkGen()
                tupleWordMask = killedWordsMask
                tupleBits = 0L
            }
            liveTuples <= scanCost -> {
                pruneMode = PRUNE_MODE_LIVE
                nextMarkGen()
                colMin.fill(Long.MAX_VALUE)
                colMax.fill(Long.MIN_VALUE)
                tupleWordMask = activeWordsMask
                tupleBits = 0L
            }
            else -> {
                pruneMode = PRUNE_MODE_SCAN
                resetPruneCol()
            }
        }
        return true
    }

    private fun resetPruneCol() {
        pruneSubPhase = PRUNE_SCAN_RESIDUES
        pruneScanDomain = false
        pruneDomStarted = false
        pruneVid = -1
        pruneMin = Long.MAX_VALUE
        pruneMax = Long.MIN_VALUE
        pruneSupportedCount = 0
        pruneExcludeStarted = false
        toExclude.clear()
        if (pruneCol in 0 until numCols) colBuf[pruneCol].clear()
    }

    private fun runPrune(state: PropagationState, limit: Int): Boolean {
        if (activeWordsMask == 0L) return false
        if (pruneMode == PRUNE_MODE_NONE && !initPruneMode(state)) return false
        return when (pruneMode) {
            PRUNE_MODE_WATCH -> runPruneByWatch(state)
            PRUNE_MODE_LIVE -> runPruneByLive(state, limit)
            PRUNE_MODE_KILLED -> runPruneByKilled(state)
            else -> runPruneByScan(state, limit)
        }
    }

    private fun runPruneByWatch(state: PropagationState): Boolean {
        if (!pruneCollectDone) {
            collectWatchedValues(state)
            pruneCollectDone = true
            pruneCol = 0
        }
        while (pruneCol < numCols) {
            if (pruneColActive[pruneCol] && !applyKilledColumn(state, pruneCol)) return false
            pruneCol++
        }
        return true
    }

    private fun collectWatchedValues(state: PropagationState) {
        while (watchCol < numCols) {
            if (!pruneColActive[watchCol]) {
                watchCol++
                tupleWordMask = 0L
                watchCursor = -1
                continue
            }
            if (watchCursor < 0 && tupleWordMask == 0L) {
                tupleWordMask = pendingDirtyWords
            }
            val c = watchCol
            val dom = state.intDomains[variables[c]]
            val base = c * wordCount
            while (watchCursor >= 0 || tupleWordMask != 0L) {
                if (watchCursor < 0) {
                    val w = tupleWordMask.countTrailingZeroBits()
                    tupleWordMask = tupleWordMask and (tupleWordMask - 1L)
                    tupleWord = w
                    watchCursor = watchHead[base + w]
                    if (watchCursor < 0) continue
                }
                state.checkFiniteWork()
                val vid = watchCursor
                // Capture watchNext before hasSupport or unlinkWatch mutates this bucket.
                watchCursor = watchNext[vid]
                val v = valValue[vid]
                if (v !in dom) {
                    if (state.currentLevel == 0 && !state.undoLogging) unlinkWatch(vid, base + tupleWord)
                    continue
                }
                if (!hasSupport(vid)) colBuf[c].add(v)
            }
            watchCol++
        }
    }

    private fun runPruneByLive(state: PropagationState, limit: Int): Boolean {
        if (!pruneCollectDone) {
            collectLiveTuples(state)
            pruneCollectDone = true
            pruneCol = 0
        }
        while (pruneCol < numCols) {
            if (pruneColActive[pruneCol] && !applyLiveColumn(state, pruneCol, limit)) return false
            pruneCol++
        }
        return true
    }

    private fun collectLiveTuples(state: PropagationState) {
        val gen = markGen
        while (tupleBits != 0L || tupleWordMask != 0L) {
            if (tupleBits == 0L) {
                val w = tupleWordMask.countTrailingZeroBits()
                tupleWordMask = tupleWordMask and (tupleWordMask - 1L)
                tupleWord = w
                tupleBits = tupleAlive[w]
                if (tupleBits == 0L) continue
            }
            state.checkFiniteWork()
            val t = (tupleWord shl 6) + tupleBits.countTrailingZeroBits()
            tupleBits = tupleBits and (tupleBits - 1L)
            val base = t * numCols
            for (c in 0 until numCols) {
                val vid = tupleValId[base + c]
                if (markStamp[vid] != gen) {
                    markStamp[vid] = gen
                    // Keep every surviving value's watch on a live word so later watch-driven prunes stay exact.
                    val r = residuePair[vid]
                    if ((tupleAlive[valWordIdx[r]] and valWordMask[r]) == 0L) hasSupport(vid)
                    if (pruneColActive[c]) {
                        val v = valValue[vid]
                        colBuf[c].add(v)
                        if (v < colMin[c]) colMin[c] = v
                        if (v > colMax[c]) colMax[c] = v
                    }
                }
            }
        }
    }

    private fun applyLiveColumn(state: PropagationState, col: Int, limit: Int): Boolean {
        val buf = colBuf[col]
        val supported = buf.size
        if (supported == 0) return false
        val variable = variables[col]
        val dom = state.intDomains[variable]
        if (dom.valueCount == supported.toLong()) {
            colHasUnindexed[col] = false
            return true
        }
        val min = colMin[col]
        val max = colMax[col]
        val needTighten = min > dom.min || max < dom.max
        val reason = ensureReason(state)
        if (needTighten && (!state.tightenIntMin(variable, min, reason) ||
                !state.tightenIntMax(variable, max, reason))
        ) {
            return false
        }
        val afterBounds = state.intDomains[variable]
        if (afterBounds.valueCount == supported.toLong()) {
            colHasUnindexed[col] = false
            return true
        }
        if (afterBounds.spanOrNull(limit.toLong()) == null) {
            colHasUnindexed[col] = true
            return true
        }
        val survivors = buf.toLongArray()
        if (survivors.size > 1) survivors.sort()
        if (!state.restrictIntToSurvivors(variable, survivors, reason)) return false
        colHasUnindexed[col] = false
        return true
    }

    private fun runPruneByKilled(state: PropagationState): Boolean {
        if (!pruneCollectDone) {
            collectKilledTuples(state)
            pruneCollectDone = true
            pruneCol = 0
        }
        while (pruneCol < numCols) {
            if (pruneColActive[pruneCol] && !applyKilledColumn(state, pruneCol)) return false
            pruneCol++
        }
        return true
    }

    private fun collectKilledTuples(state: PropagationState) {
        val gen = markGen
        while (tupleBits != 0L || tupleWordMask != 0L) {
            if (tupleBits == 0L) {
                val w = tupleWordMask.countTrailingZeroBits()
                tupleWordMask = tupleWordMask and (tupleWordMask - 1L)
                tupleWord = w
                tupleBits = killedBits[w]
                if (tupleBits == 0L) continue
            }
            state.checkFiniteWork()
            val t = (tupleWord shl 6) + tupleBits.countTrailingZeroBits()
            tupleBits = tupleBits and (tupleBits - 1L)
            val base = t * numCols
            for (c in 0 until numCols) {
                if (!pruneColActive[c]) continue
                val vid = tupleValId[base + c]
                if (markStamp[vid] != gen) {
                    markStamp[vid] = gen
                    val v = valValue[vid]
                    if (v in state.intDomains[variables[c]] && !hasSupport(vid)) {
                        colBuf[c].add(v)
                    }
                }
            }
        }
    }

    private fun applyKilledColumn(state: PropagationState, col: Int): Boolean {
        val buf = colBuf[col]
        if (buf.size == 0) return true
        val variable = variables[col]
        val dom = state.intDomains[variable]
        val arr = buf.toLongArray()
        if (arr.size > 1) arr.sort()
        var loIdx = 0
        while (loIdx < arr.size && arr[loIdx] < dom.min) loIdx++
        var hiIdx = arr.size - 1
        while (hiIdx >= loIdx && arr[hiIdx] > dom.max) hiIdx--
        if (loIdx > hiIdx) return true
        var minCursor = dom.min
        while (loIdx <= hiIdx && arr[loIdx] == minCursor) {
            loIdx++
            if (minCursor == dom.max) return false
            minCursor = dom.higher(minCursor)
        }
        var maxCursor = dom.max
        while (hiIdx >= loIdx && arr[hiIdx] == maxCursor) {
            hiIdx--
            maxCursor = dom.lower(maxCursor)
        }
        val reason = ensureReason(state)
        if (minCursor > dom.min && !state.tightenIntMin(variable, minCursor, reason)) return false
        if (maxCursor < dom.max && !state.tightenIntMax(variable, maxCursor, reason)) return false
        if (loIdx <= hiIdx) {
            val interior = if (loIdx == 0 && hiIdx == arr.size - 1) arr else arr.copyOfRange(loIdx, hiIdx + 1)
            if (!state.excludeIntValues(variable, interior, reason)) return false
        }
        return true
    }

    private fun runPruneByScan(state: PropagationState, limit: Int): Boolean {
        while (pruneCol < numCols) {
            if (pruneColActive[pruneCol] && !pruneColumnFromResidues(state, pruneCol, limit)) return false
            pruneCol++
            resetPruneCol()
        }
        return true
    }

    private fun pruneColumnFromResidues(state: PropagationState, col: Int, limit: Int): Boolean {
        val variable = variables[col]
        if (pruneSubPhase == PRUNE_SCAN_RESIDUES) {
            scanResiduesForColumn(state, col, state.intDomains[variable])
            if (pruneSupportedCount == 0) return false
            pruneSubPhase = PRUNE_APPLY
        }
        if (pruneSubPhase == PRUNE_APPLY) {
            if (!applyPruneResults(state, col, limit)) return false
            pruneSubPhase = PRUNE_UNINDEXED
            pruneExcludeStarted = false
        }
        val afterApply = state.intDomains[variable]
        if (afterApply.valueCount == pruneSupportedCount.toLong()) {
            colHasUnindexed[col] = false
            return true
        }
        return excludeUnsupportedInDomain(state, col, pruneSupportedCount, limit)
    }

    private fun scanResiduesForColumn(state: PropagationState, col: Int, dom: IntDomain) {
        val start = colValStart[col]
        val end = colValStart[col + 1]
        if (pruneVid < 0 && !pruneDomStarted) {
            pruneScanDomain = dom.valueCount < (end - start).toLong()
            if (pruneScanDomain) {
                pruneDomVal = dom.min
                pruneDomStarted = true
            } else {
                pruneVid = start
            }
        }
        if (pruneScanDomain) {
            val map = valToId[col]
            while (true) {
                val v = pruneDomVal
                state.checkFiniteWork()
                val localId = map.getOrDefault(v, -1)
                if (localId >= 0 && hasSupport(start + localId)) {
                    recordSupportedValue(col, v)
                } else {
                    toExclude.add(v)
                }
                if (v == dom.max) break
                pruneDomVal = dom.higher(v)
            }
        } else {
            while (pruneVid < end) {
                val vid = pruneVid
                state.checkFiniteWork()
                val v = valValue[vid]
                if (v in dom) {
                    if (hasSupport(vid)) recordSupportedValue(col, v) else toExclude.add(v)
                }
                pruneVid = vid + 1
            }
        }
    }

    private fun recordSupportedValue(col: Int, v: Long) {
        pruneSupportedCount++
        colBuf[col].add(v)
        if (v < pruneMin) pruneMin = v
        if (v > pruneMax) pruneMax = v
    }

    private fun applyPruneResults(state: PropagationState, col: Int, limit: Int): Boolean {
        val variable = variables[col]
        val dom = state.intDomains[variable]
        val needTighten = pruneMin > dom.min || pruneMax < dom.max
        if (!needTighten && dom.valueCount == pruneSupportedCount.toLong()) return true
        val reason = ensureReason(state)
        if (needTighten && (!state.tightenIntMin(variable, pruneMin, reason) ||
                !state.tightenIntMax(variable, pruneMax, reason))
        ) {
            return false
        }
        val afterBounds = state.intDomains[variable]
        if (afterBounds.valueCount == pruneSupportedCount.toLong()) return true
        if (afterBounds.spanOrNull(limit.toLong()) != null &&
            pruneSupportedCount.toLong() < afterBounds.valueCount - pruneSupportedCount.toLong()
        ) {
            val survivors = colBuf[col].toLongArray()
            if (survivors.size > 1) survivors.sort()
            return state.restrictIntToSurvivors(variable, survivors, reason)
        }
        if (toExclude.size > 0) {
            val interior = collectSortedInterior(afterBounds)
            if (interior != null && !state.excludeIntValues(variable, interior, reason)) return false
        }
        return true
    }

    private fun collectSortedInterior(dom: IntDomain): LongArray? {
        var count = 0
        val min = dom.min
        val max = dom.max
        for (i in 0 until toExclude.size) {
            val v = toExclude[i]
            if (v > min && v < max && v in dom) count++
        }
        if (count == 0) return null
        val out = LongArray(count)
        var pos = 0
        for (i in 0 until toExclude.size) {
            val v = toExclude[i]
            if (v > min && v < max && v in dom) out[pos++] = v
        }
        if (count > 1) out.sort()
        return out
    }

    private fun excludeUnsupportedInDomain(
        state: PropagationState,
        col: Int,
        supportedCount: Int,
        limit: Int,
    ): Boolean {
        val variable = variables[col]
        val dom = state.intDomains[variable]
        if (!pruneExcludeStarted) {
            if (dom.valueCount == supportedCount.toLong()) {
                colHasUnindexed[col] = false
                return true
            }
            val span = dom.spanOrNull(limit.toLong())
            if (span == null) {
                colHasUnindexed[col] = true
                return true
            }
            if (span.size == supportedCount) {
                colHasUnindexed[col] = false
                return true
            }
            toExclude.clear()
            pruneExcludeNext = dom.min
            pruneExcludeStarted = true
        }
        val start = colValStart[col]
        val map = valToId[col]
        var value: Long? = dom.ceilingOrNull(pruneExcludeNext)
        while (value != null) {
            pruneExcludeNext = value
            state.checkFiniteWork()
            val localId = map.getOrDefault(value, -1)
            if (localId < 0 || !hasSupport(start + localId)) toExclude.add(value)
            value = if (value == dom.max) null else dom.higher(value)
        }
        if (toExclude.size > 0) {
            val reason = ensureReason(state)
            if (!state.excludeIntValues(variable, toExclude.toLongArray(), reason)) return false
        }
        colHasUnindexed[col] = false
        return true
    }

    private fun hasSupport(vid: Int): Boolean {
        var overlap = valWordsMask[vid] and activeWordsMask
        if (overlap == 0L) return false
        val r = residuePair[vid]
        if ((tupleAlive[valWordIdx[r]] and valWordMask[r]) != 0L) return true
        val pStart = valWordOffsets[vid]
        val pEnd = valWordOffsets[vid + 1]
        if (pEnd - pStart == wordCount) {
            while (overlap != 0L) {
                val w = overlap.countTrailingZeroBits()
                overlap = overlap and (overlap - 1L)
                val p = pStart + w
                if (p != r && (tupleAlive[w] and valWordMask[p]) != 0L) {
                    moveWatch(vid, p)
                    return true
                }
            }
            return false
        }
        for (p in pStart until pEnd) {
            if (p != r && (tupleAlive[valWordIdx[p]] and valWordMask[p]) != 0L) {
                moveWatch(vid, p)
                return true
            }
        }
        return false
    }

    private fun unlinkWatch(vid: Int, bucket: Int) {
        val prev = watchPrev[vid]
        if (prev < 0 && watchHead[bucket] != vid) return
        val next = watchNext[vid]
        if (prev >= 0) watchNext[prev] = next else watchHead[bucket] = next
        if (next >= 0) watchPrev[next] = prev
        watchPrev[vid] = -1
        watchNext[vid] = -1
        watchSize[bucket]--
    }

    private fun moveWatch(vid: Int, newPair: Int) {
        val oldW = valWordIdx[residuePair[vid]]
        val newW = valWordIdx[newPair]
        residuePair[vid] = newPair
        if (oldW == newW) return
        val col = colOfVid[vid]
        unlinkWatch(vid, watchBucket(col, oldW))
        val newBucket = watchBucket(col, newW)
        val head = watchHead[newBucket]
        watchNext[vid] = head
        if (head >= 0) watchPrev[head] = vid
        watchHead[newBucket] = vid
        watchSize[newBucket]++
    }

    private fun ensureReason(state: PropagationState): IntArray? {
        if (!filterReasonReady) {
            filterReason = when {
                state.currentLevel == 0 || !state.trackExplanations -> null
                state.undoLogging && filterFactorId in 0 until state.totalFactorCount ->
                    state.lazyReason(emptyIntArray(), filterFactorId)
                else -> collectHoleAndBoundAntecedents(state, roles)
            }
            filterReasonReady = true
        }
        return filterReason
    }

    private fun logUndoFrame(state: PropagationState) {
        var flags = if (synced) 1 else 0
        for (c in 0 until numCols) {
            if (colHasUnindexed[c]) flags = flags or (1 shl (c + 1))
        }
        undoSynced.add(flags)
        undoActiveMask.add(activeWordsMask)
        for (w in 0 until wordCount) undoAliveFlat.add(tupleAlive[w])
        if (synced) {
            for (c in 0 until numCols) {
                undoDomainsFlat.add(syncedDomains[c])
                undoHoleCountsFlat.add(syncedHoleCount[c])
                undoRootHoleCountsFlat.add(syncedRootHoleCount[c])
                undoSurvivorsFlat.add(syncedSurvivor[c])
            }
        }
        state.logReversible(tableTrail)
    }

    private fun restoreFrame() {
        val last = undoSynced.size - 1
        val flags = undoSynced[last]
        val wasSynced = (flags and 1) != 0
        val prevActive = undoActiveMask[last]
        undoSynced.truncateTo(last)
        undoActiveMask.truncateTo(last)
        val aliveStart = undoAliveFlat.size - wordCount
        for (w in 0 until wordCount) tupleAlive[w] = undoAliveFlat[aliveStart + w]
        undoAliveFlat.truncateTo(aliveStart)
        activeWordsMask = prevActive
        synced = wasSynced
        if (wasSynced) {
            val domStart = undoDomainsFlat.size - numCols
            val holeStart = undoHoleCountsFlat.size - numCols
            for (c in 0 until numCols) {
                syncedDomains[c] = undoDomainsFlat[domStart + c]
                syncedHoleCount[c] = undoHoleCountsFlat[holeStart + c]
                syncedRootHoleCount[c] = undoRootHoleCountsFlat[holeStart + c]
                syncedSurvivor[c] = undoSurvivorsFlat[domStart + c]
            }
            for (c in numCols - 1 downTo 0) {
                undoDomainsFlat.removeAt(domStart + c)
                undoSurvivorsFlat.removeAt(domStart + c)
            }
            undoHoleCountsFlat.truncateTo(holeStart)
            undoRootHoleCountsFlat.truncateTo(holeStart)
        } else {
            syncedDomains.fill(null)
            syncedHoleCount.fill(0)
            syncedRootHoleCount.fill(0)
            syncedSurvivor.fill(null)
        }
        for (c in 0 until numCols) colHasUnindexed[c] = (flags and (1 shl (c + 1))) != 0
        pendingDirtyWords = 0L
        pendingOnlyChangedCol = -1
        clearKilledBits()
        clearCursor()
    }

    private fun park(state: PropagationState) {
        filterUndoSize = state.undo.size
        filterPropagations = state.propagations
        filterLevel = state.currentLevel
        for (c in 0 until numCols) filterDomains[c] = state.intDomains[variables[c]]
    }

    private fun clearCursor() {
        filterPhase = CT_IDLE
        filterReason = null
        filterReasonReady = false
        pruneMode = PRUNE_MODE_NONE
        pruneCollectDone = false
        watchCol = 0
        watchCursor = -1
        toExclude.clear()
        for (c in 0 until numCols) colBuf[c].clear()
    }
}
