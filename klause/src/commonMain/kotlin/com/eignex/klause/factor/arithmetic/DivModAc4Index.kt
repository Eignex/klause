package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

private const val AC4_IDLE = 0
private const val AC4_INIT_KILL = 1
private const val AC4_INIT_PRUNE_ZEROS = 2
private const val AC4_INIT_PRUNE_UNINDEXED = 3
private const val AC4_DELTA = 4
private const val AC4_PRUNE_ZEROS = 5

private const val DELTA_START = 0
private const val DELTA_PLUS_BUILD = 1
private const val DELTA_PLUS_INTERSECT = 2
private const val DELTA_MINUS_LOW = 3
private const val DELTA_MINUS_HIGH = 4
private const val DELTA_MINUS_INT = 5
private const val DELTA_SCAN_COL = 6

// Reversible AC-4 + Compact-Table support maintainer for cached DivMod tables (at most DIV_MOD_MAX_PAIRS tuples).
// Tracks live tuples in a <=64-word bitset and per-value support counts trailed by killed tuple indices, so
// incremental domain narrowings touch only newly killed tuples instead of rescanning the full table.
internal class DivModAc4Index(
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
    private var colInitCounts: Array<IntArrayList>? = Array(numCols) { IntArrayList() }
    private var colLastWord: Array<IntArrayList>? = Array(numCols) { IntArrayList() }
    private var colWordPairs: Array<IntArrayList>? = Array(numCols) { IntArrayList() }
    private val colMinVal = LongArray(numCols) { Long.MAX_VALUE }
    private val colMaxVal = LongArray(numCols) { Long.MIN_VALUE }
    private val tupleValId = IntArray(maxTuples * numCols)
    var tupleCount: Int = 0
        private set

    private var indexed = false
    private var indexStarted = false
    private var indexTuple = 0
    private val colValStart = IntArray(numCols + 1)
    private var valValue = LongArray(0)
    private var valCol = ByteArray(0)
    private var initSupportCount = IntArray(0)
    private var valWordOffsets = IntArray(0)
    private var valWordIdx = IntArray(0)
    private var valWordMask = LongArray(0)
    private var writeCursor = IntArray(0)
    private var wordCount = 0

    // Reversible state restored by ac4Trail on state.undoTo.
    private var tupleAlive = LongArray(0)
    private var liveTuples = 0
    private var supportCount = IntArray(0)
    private val colSupportedCount = IntArray(numCols)
    private val colHasUnindexed = BooleanArray(numCols)
    private val killedTrail = IntArrayList()
    private var synced = false
    private val syncedDomains = arrayOfNulls<IntDomain>(numCols)
    private val zeroQueue = IntArrayList()
    private var pruneZeroPos = 0

    // Undo frames pushed onto state.undo.revTrail.
    private val undoSynced = IntArrayList()
    private val undoKilledMark = IntArrayList()
    private val undoDomains = ArrayList<Array<IntDomain?>?>()
    private val ac4Trail = object : Trailed {
        override fun restore() {
            restoreFrame()
        }
    }

    // Reusable work buffer for CT-plus keep masks and resumable cursor state across finite work grants.
    private var scratchMask = LongArray(0)
    private var filterPhase = AC4_IDLE
    private var filterUndoSize = 0
    private var filterPropagations = 0L
    private var filterLevel = 0
    private val filterDomains = arrayOfNulls<IntDomain>(numCols)
    private var filterReasonReady = false
    private var filterReason: IntArray? = null

    private var initCol = 0
    private var initVid = 0
    private var initPair = 0
    private var initPlusActive = false
    private var initPlusStep = DELTA_START

    private var pruneCol = 0
    private var pruneBoundsDone = false
    private var pruneExcludeStarted = false
    private var pruneExcludeNext = 0L
    private var boundScanCol = -1
    private var boundScanVid = 0
    private var boundScanMin = Long.MAX_VALUE
    private var boundScanMax = Long.MIN_VALUE

    private var deltaCol = 0
    private var deltaStep = DELTA_START
    private var deltaCursorVal = 0L
    private var deltaWord = 0
    private var deltaPair = -1
    private var deltaVid = -1
    private var deltaRemovedSoFar = 0L
    private var deltaTargetRemoved = 0L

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
        val counts = checkNotNull(colInitCounts)
        val lastWords = checkNotNull(colLastWord)
        val pairs = checkNotNull(colWordPairs)
        for (c in 0 until numCols) {
            val v = roleScratch[roleOfCol[c]]
            val map = valToId[c]
            var localId = map.getOrDefault(v, -1)
            if (localId < 0) {
                localId = values[c].size
                map.put(v, localId)
                values[c].add(v)
                counts[c].add(1)
                lastWords[c].add(w)
                pairs[c].add(1)
                if (v < colMinVal[c]) colMinVal[c] = v
                if (v > colMaxVal[c]) colMaxVal[c] = v
            } else {
                counts[c][localId] = counts[c][localId] + 1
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
                }
            }
        }
        finishIndexSetup()
    }

    private fun prepareIndexArrays() {
        val values = checkNotNull(colValValues)
        val counts = checkNotNull(colInitCounts)
        val pairs = checkNotNull(colWordPairs)
        var offset = 0
        for (c in 0 until numCols) {
            colValStart[c] = offset
            val count = values[c].size
            colSupportedCount[c] = count
            offset += count
        }
        colValStart[numCols] = offset
        val totalVals = offset
        valValue = LongArray(totalVals)
        valCol = ByteArray(totalVals)
        initSupportCount = IntArray(totalVals)
        valWordOffsets = IntArray(totalVals + 1)
        var pairOffset = 0
        for (c in 0 until numCols) {
            val base = colValStart[c]
            val cValues = values[c]
            val cCounts = counts[c]
            val cPairs = pairs[c]
            for (i in 0 until cValues.size) {
                val vid = base + i
                valValue[vid] = cValues[i]
                valCol[vid] = c.toByte()
                initSupportCount[vid] = cCounts[i]
                valWordOffsets[vid] = pairOffset
                pairOffset += cPairs[i]
            }
        }
        valWordOffsets[totalVals] = pairOffset
        valWordIdx = IntArray(pairOffset)
        valWordMask = LongArray(pairOffset)
        writeCursor = valWordOffsets.copyOf(totalVals)
        releaseBuildBuffers()
    }

    private fun finishIndexSetup() {
        wordCount = (tupleCount + 63) ushr 6
        tupleAlive = LongArray(wordCount) { w ->
            val remaining = tupleCount - (w shl 6)
            if (remaining >= 64) -1L else (1L shl remaining) - 1L
        }
        liveTuples = tupleCount
        supportCount = initSupportCount.copyOf()
        scratchMask = LongArray(wordCount)
        writeCursor = IntArray(0)
        indexed = true
    }

    private fun releaseBuildBuffers() {
        colValValues = null
        colInitCounts = null
        colLastWord = null
        colWordPairs = null
    }

    fun propagate(state: PropagationState, priorReason: IntArray?, limit: Int): Boolean {
        ensureIndexed(state)
        if (tupleCount == 0) return false
        if (synced && filterPhase == AC4_IDLE && domainsUnchanged(state)) return true
        val resuming = canResume(state)
        if (!resuming) {
            if (synced && anyDomainWidened(state)) resetSyncedState()
            if (state.undoLogging) logUndoFrame(state)
            beginFilter(priorReason)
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
        unwindKills(0)
        synced = false
        syncedDomains.fill(null)
        colHasUnindexed.fill(false)
        zeroQueue.clear()
        pruneZeroPos = 0
    }

    private fun canResume(state: PropagationState): Boolean =
        filterPhase != AC4_IDLE &&
            state.undo.size == filterUndoSize &&
            state.propagations == filterPropagations &&
            state.currentLevel == filterLevel &&
            variables.indices.all { state.intDomains[variables[it]] === filterDomains[it] }

    private fun beginFilter(priorReason: IntArray?) {
        filterReason = priorReason
        filterReasonReady = priorReason != null
        boundScanCol = -1
        if (!synced) {
            filterPhase = AC4_INIT_KILL
            initCol = 0
            initVid = 0
            initPair = 0
            initPlusActive = false
            initPlusStep = DELTA_START
        } else {
            filterPhase = AC4_DELTA
            deltaCol = 0
            deltaStep = DELTA_START
            deltaPair = -1
            deltaVid = -1
        }
    }

    private fun runFilter(state: PropagationState, limit: Int): Boolean {
        if (filterPhase == AC4_INIT_KILL) {
            if (!runInitialKill(state)) return false
            filterPhase = AC4_INIT_PRUNE_ZEROS
        }
        if (filterPhase == AC4_INIT_PRUNE_ZEROS) {
            if (!runPruneZeros(state)) return false
            filterPhase = AC4_INIT_PRUNE_UNINDEXED
            pruneCol = 0
            pruneBoundsDone = false
            pruneExcludeStarted = false
        }
        if (filterPhase == AC4_INIT_PRUNE_UNINDEXED) {
            if (!runInitialPruneUnindexed(state, limit)) return false
            completeSync(state)
            return true
        }
        if (filterPhase == AC4_DELTA) {
            if (!runDelta(state)) return false
            filterPhase = AC4_PRUNE_ZEROS
        }
        if (!runPruneZeros(state)) return false
        completeSync(state)
        return true
    }

    private fun completeSync(state: PropagationState) {
        synced = true
        for (c in 0 until numCols) syncedDomains[c] = state.intDomains[variables[c]]
        zeroQueue.clear()
        pruneZeroPos = 0
    }

    private fun runInitialKill(state: PropagationState): Boolean {
        if (initCol == 0 && initVid == 0 && !initPlusActive) {
            for (c in 0 until numCols) {
                val dom = state.intDomains[variables[c]]
                if (dom.min > colMaxVal[c] || dom.max < colMinVal[c]) return false
            }
        }
        while (initCol < numCols) {
            val dom = state.intDomains[variables[initCol]]
            val start = colValStart[initCol]
            val end = colValStart[initCol + 1]
            val colValues = end - start
            val allCovered = dom.min <= colMinVal[initCol] && dom.max >= colMaxVal[initCol] && dom.holeCount == 0L
            if (!allCovered) {
                if (initPlusActive || dom.valueCount * 2L < colValues.toLong()) {
                    initPlusActive = true
                    if (!runInitialKillPlus(state, initCol, dom)) return false
                    initPlusActive = false
                } else {
                    if (!runInitialKillMinus(state, dom, start, end)) return false
                }
            }
            initCol++
            initVid = 0
            initPair = 0
            initPlusStep = DELTA_START
        }
        return liveTuples > 0
    }

    private fun runInitialKillPlus(state: PropagationState, col: Int, dom: IntDomain): Boolean {
        if (initPlusStep == DELTA_START) {
            scratchMask.fill(0L)
            deltaCursorVal = dom.min
            deltaVid = -1
            deltaPair = -1
            initPlusStep = DELTA_PLUS_BUILD
        }
        if (initPlusStep == DELTA_PLUS_BUILD) {
            buildKeepMask(state, col, dom)
            deltaWord = 0
            initPlusStep = DELTA_PLUS_INTERSECT
        }
        return intersectKeepMask(state)
    }

    private fun runInitialKillMinus(state: PropagationState, dom: IntDomain, start: Int, end: Int): Boolean {
        var vid = if (initVid < start) start else initVid
        while (vid < end) {
            initVid = vid
            if (initPair == 0) state.checkFiniteWork()
            if (valValue[vid] !in dom) {
                val pStart = if (initPair == 0) valWordOffsets[vid] else initPair
                val pEnd = valWordOffsets[vid + 1]
                for (p in pStart until pEnd) {
                    initPair = p
                    if (!killWordBits(state, valWordIdx[p], valWordMask[p])) return false
                }
                initPair = 0
            }
            vid++
        }
        return true
    }

    // After zero-support indexed values are pruned, only values absent from valToId[col] can still remain
    // unsupported. Skip columns whose domain count already matches colSupportedCount[col].
    private fun runInitialPruneUnindexed(state: PropagationState, limit: Int): Boolean {
        while (pruneCol < numCols) {
            if (!pruneUnindexedColumn(state, pruneCol, limit)) return false
            pruneCol++
            pruneBoundsDone = false
            pruneExcludeStarted = false
        }
        return true
    }

    private fun pruneUnindexedColumn(state: PropagationState, col: Int, limit: Int): Boolean {
        val supported = colSupportedCount[col]
        if (supported == 0) return false
        val variable = variables[col]
        val dom0 = state.intDomains[variable]
        if (dom0.valueCount == supported.toLong()) {
            colHasUnindexed[col] = false
            return true
        }
        if (!pruneBoundsDone) {
            if (!tightenLiveBounds(state, col)) return false
            pruneBoundsDone = true
            pruneExcludeStarted = false
        }
        val dom = state.intDomains[variable]
        if (dom.valueCount == supported.toLong()) {
            colHasUnindexed[col] = false
            return true
        }
        val span = dom.spanOrNull(limit.toLong())
        if (span == null) {
            colHasUnindexed[col] = true
            return true
        }
        if (span.size == supported) {
            colHasUnindexed[col] = false
            return true
        }
        val start = colValStart[col]
        val map = valToId[col]
        val reason = ensureReason(state)
        var value = if (pruneExcludeStarted) dom.ceilingOrNull(pruneExcludeNext) else dom.min
        pruneExcludeStarted = true
        while (value != null) {
            pruneExcludeNext = value
            state.checkFiniteWork()
            val next = if (value == dom.max) null else dom.higher(value)
            val localId = map.getOrDefault(value, -1)
            if ((localId < 0 || supportCount[start + localId] == 0) &&
                !state.excludeIntValue(variable, value, reason)
            ) {
                return false
            }
            value = next
        }
        colHasUnindexed[col] = false
        return true
    }

    private fun tightenLiveBounds(state: PropagationState, col: Int): Boolean {
        val start = colValStart[col]
        val end = colValStart[col + 1]
        if (boundScanCol != col) {
            boundScanCol = col
            boundScanVid = start
            boundScanMin = Long.MAX_VALUE
            boundScanMax = Long.MIN_VALUE
        }
        while (boundScanVid < end) {
            val vid = boundScanVid
            state.checkFiniteWork()
            if (supportCount[vid] > 0) {
                val v = valValue[vid]
                if (v < boundScanMin) boundScanMin = v
                if (v > boundScanMax) boundScanMax = v
            }
            boundScanVid = vid + 1
        }
        val minVal = boundScanMin
        val maxVal = boundScanMax
        boundScanCol = -1
        if (minVal > maxVal) return false
        val variable = variables[col]
        val dom = state.intDomains[variable]
        if (minVal <= dom.min && maxVal >= dom.max) return true
        val reason = ensureReason(state)
        return state.tightenIntMin(variable, minVal, reason) && state.tightenIntMax(variable, maxVal, reason)
    }

    private fun runDelta(state: PropagationState): Boolean {
        while (deltaCol < numCols) {
            val prev = checkNotNull(syncedDomains[deltaCol])
            val curr = state.intDomains[variables[deltaCol]]
            if (curr !== prev && !applyColumnDelta(state, deltaCol, prev, curr)) return false
            deltaCol++
            deltaStep = DELTA_START
            deltaPair = -1
            deltaVid = -1
        }
        return liveTuples > 0
    }

    private fun applyColumnDelta(state: PropagationState, col: Int, prev: IntDomain, curr: IntDomain): Boolean {
        if (deltaStep == DELTA_START) {
            val removedCount = prev.valueCount - curr.valueCount
            if (removedCount <= 0L) return true
            val colValues = (colValStart[col + 1] - colValStart[col]).toLong()
            deltaPair = -1
            deltaVid = -1
            if (colValues <= curr.valueCount && colValues <= removedCount) {
                deltaVid = colValStart[col]
                deltaStep = DELTA_SCAN_COL
            } else if (curr.valueCount < removedCount) {
                scratchMask.fill(0L)
                deltaCursorVal = curr.min
                deltaStep = DELTA_PLUS_BUILD
            } else {
                deltaRemovedSoFar = 0L
                deltaTargetRemoved = removedCount
                deltaStep = when {
                    prev.min < curr.min -> {
                        deltaCursorVal = prev.min
                        DELTA_MINUS_LOW
                    }
                    prev.max > curr.max -> {
                        deltaCursorVal = prev.max
                        DELTA_MINUS_HIGH
                    }
                    else -> {
                        deltaCursorVal = prev.higher(curr.min)
                        DELTA_MINUS_INT
                    }
                }
            }
        }
        return when (deltaStep) {
            DELTA_SCAN_COL -> applyDeltaScanColumn(state, col, curr)
            DELTA_PLUS_BUILD, DELTA_PLUS_INTERSECT -> applyDeltaPlus(state, col, curr)
            else -> applyDeltaMinus(state, col, prev, curr)
        }
    }

    private fun applyDeltaScanColumn(state: PropagationState, col: Int, curr: IntDomain): Boolean {
        val end = colValStart[col + 1]
        while (deltaVid < end) {
            val vid = deltaVid
            if (deltaPair < 0) state.checkFiniteWork()
            if (deltaPair >= 0 || (supportCount[vid] > 0 && valValue[vid] !in curr)) {
                val pStart = if (deltaPair < 0) valWordOffsets[vid] else deltaPair
                val pEnd = valWordOffsets[vid + 1]
                for (p in pStart until pEnd) {
                    deltaPair = p
                    val w = valWordIdx[p]
                    val mask = valWordMask[p]
                    if ((tupleAlive[w] and mask) != 0L) {
                        if (!killWordBits(state, w, mask)) return false
                    } else {
                        state.checkFiniteWork()
                    }
                }
                deltaPair = -1
            }
            deltaVid = vid + 1
        }
        return true
    }

    private fun applyDeltaPlus(state: PropagationState, col: Int, curr: IntDomain): Boolean {
        if (deltaStep == DELTA_PLUS_BUILD) {
            buildKeepMask(state, col, curr)
            deltaWord = 0
            deltaStep = DELTA_PLUS_INTERSECT
        }
        return intersectKeepMask(state)
    }

    private fun buildKeepMask(state: PropagationState, col: Int, dom: IntDomain) {
        val map = valToId[col]
        val start = colValStart[col]
        while (true) {
            val v = deltaCursorVal
            if (deltaPair < 0) {
                state.checkFiniteWork()
                val localId = map.getOrDefault(v, -1)
                if (localId >= 0) {
                    val vid = start + localId
                    deltaVid = vid
                    deltaPair = valWordOffsets[vid]
                }
            }
            if (deltaPair >= 0) {
                val pEnd = valWordOffsets[deltaVid + 1]
                while (deltaPair < pEnd) {
                    state.checkFiniteWork()
                    val p = deltaPair++
                    val w = valWordIdx[p]
                    scratchMask[w] = scratchMask[w] or valWordMask[p]
                }
                deltaPair = -1
                deltaVid = -1
            }
            if (v == dom.max) break
            deltaCursorVal = dom.higher(v)
        }
    }

    private fun intersectKeepMask(state: PropagationState): Boolean {
        while (deltaWord < wordCount) {
            val w = deltaWord
            val toKill = tupleAlive[w] and scratchMask[w].inv()
            if (toKill != 0L) {
                if (!killWordBits(state, w, toKill)) return false
            } else {
                state.checkFiniteWork()
            }
            deltaWord = w + 1
        }
        return liveTuples > 0
    }

    private fun applyDeltaMinus(state: PropagationState, col: Int, prev: IntDomain, curr: IntDomain): Boolean {
        if (deltaStep == DELTA_MINUS_LOW) {
            while (deltaCursorVal < curr.min) {
                if (!killValue(state, col, deltaCursorVal)) return false
                deltaRemovedSoFar++
                deltaCursorVal = prev.higher(deltaCursorVal)
            }
            deltaStep = when {
                prev.max > curr.max -> {
                    deltaCursorVal = prev.max
                    DELTA_MINUS_HIGH
                }
                deltaRemovedSoFar < deltaTargetRemoved -> {
                    deltaCursorVal = prev.higher(curr.min)
                    DELTA_MINUS_INT
                }
                else -> return true
            }
        }
        if (deltaStep == DELTA_MINUS_HIGH) {
            while (deltaCursorVal > curr.max) {
                if (!killValue(state, col, deltaCursorVal)) return false
                deltaRemovedSoFar++
                deltaCursorVal = prev.lower(deltaCursorVal)
            }
            if (deltaRemovedSoFar >= deltaTargetRemoved) return true
            deltaCursorVal = prev.higher(curr.min)
            deltaStep = DELTA_MINUS_INT
        }
        while (deltaRemovedSoFar < deltaTargetRemoved && deltaCursorVal < curr.max) {
            if (deltaPair < 0) state.checkFiniteWork()
            if (deltaPair >= 0 || deltaCursorVal !in curr) {
                if (!killValue(state, col, deltaCursorVal)) return false
                deltaRemovedSoFar++
            }
            deltaCursorVal = prev.higher(deltaCursorVal)
        }
        return true
    }

    private fun killValue(state: PropagationState, col: Int, value: Long): Boolean {
        if (deltaPair < 0) {
            state.checkFiniteWork()
            val localId = valToId[col].getOrDefault(value, -1)
            if (localId < 0) return true
            val vid = colValStart[col] + localId
            deltaVid = vid
            deltaPair = valWordOffsets[vid]
        }
        val pEnd = valWordOffsets[deltaVid + 1]
        while (deltaPair < pEnd) {
            val p = deltaPair
            val w = valWordIdx[p]
            val mask = valWordMask[p]
            if ((tupleAlive[w] and mask) != 0L) {
                if (!killWordBits(state, w, mask)) return false
            } else {
                state.checkFiniteWork()
            }
            deltaPair = p + 1
        }
        deltaPair = -1
        deltaVid = -1
        return true
    }

    private fun killWordBits(state: PropagationState, w: Int, mask: Long): Boolean {
        var bits = tupleAlive[w] and mask
        while (bits != 0L) {
            state.checkFiniteWork()
            val bit = bits and -bits
            val t = (w shl 6) + bit.countTrailingZeroBits()
            tupleAlive[w] = tupleAlive[w] and bit.inv()
            bits = bits and bit.inv()
            killedTrail.add(t)
            liveTuples--
            val base = t * numCols
            for (c in 0 until numCols) {
                val vid = tupleValId[base + c]
                val remaining = --supportCount[vid]
                if (remaining == 0) {
                    colSupportedCount[c]--
                    if (valValue[vid] in state.intDomains[variables[c]]) zeroQueue.add(vid)
                }
            }
            if (liveTuples == 0) return false
        }
        return true
    }

    private fun runPruneZeros(state: PropagationState): Boolean {
        if (liveTuples == 0) return false
        while (pruneZeroPos < zeroQueue.size) {
            val vid = zeroQueue[pruneZeroPos]
            val col = valCol[vid].toInt()
            val variable = variables[col]
            val value = valValue[vid]
            val dom = state.intDomains[variable]
            if (value in dom) {
                val atEndpoint = value == dom.min || value == dom.max
                if (atEndpoint && colHasUnindexed[col]) {
                    if (!tightenLiveBounds(state, col)) return false
                } else {
                    state.checkFiniteWork()
                    val reason = ensureReason(state)
                    if (!state.excludeIntValue(variable, value, reason)) return false
                }
            }
            pruneZeroPos++
        }
        return true
    }

    private fun ensureReason(state: PropagationState): IntArray? {
        if (!filterReasonReady) {
            filterReason = if (state.currentLevel == 0) null else collectHoleAndBoundAntecedents(state, roles)
            filterReasonReady = true
        }
        return filterReason
    }

    private fun logUndoFrame(state: PropagationState) {
        undoSynced.add(if (synced) 1 else 0)
        undoKilledMark.add(killedTrail.size)
        undoDomains.add(if (synced) syncedDomains.copyOf() else null)
        state.logReversible(ac4Trail)
    }

    private fun restoreFrame() {
        val last = undoSynced.size - 1
        val wasSynced = undoSynced[last] == 1
        val mark = undoKilledMark[last]
        val prevDomains = undoDomains.removeAt(last)
        undoSynced.truncateTo(last)
        undoKilledMark.truncateTo(last)
        unwindKills(mark)
        synced = wasSynced
        if (prevDomains != null) prevDomains.copyInto(syncedDomains) else {
            syncedDomains.fill(null)
            colHasUnindexed.fill(false)
        }
        zeroQueue.clear()
        pruneZeroPos = 0
        clearCursor()
    }

    private fun unwindKills(mark: Int) {
        while (killedTrail.size > mark) {
            val last = killedTrail.size - 1
            val t = killedTrail[last]
            killedTrail.truncateTo(last)
            tupleAlive[t ushr 6] = tupleAlive[t ushr 6] or (1L shl (t and 63))
            liveTuples++
            val base = t * numCols
            for (c in 0 until numCols) {
                val vid = tupleValId[base + c]
                if (supportCount[vid]++ == 0) colSupportedCount[c]++
            }
        }
    }

    private fun park(state: PropagationState) {
        filterUndoSize = state.undo.size
        filterPropagations = state.propagations
        filterLevel = state.currentLevel
        for (c in 0 until numCols) filterDomains[c] = state.intDomains[variables[c]]
    }

    private fun clearCursor() {
        filterPhase = AC4_IDLE
        filterReason = null
        filterReasonReady = false
        boundScanCol = -1
    }
}
