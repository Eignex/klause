package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.lazyReason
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

private const val PRUNE_SCAN_RESIDUES = 0
private const val PRUNE_APPLY = 1
private const val PRUNE_UNINDEXED = 2

// Reversible Compact-Table support maintainer for cached DivMod tables (at most DIV_MOD_MAX_PAIRS tuples).
// Stores live tuples in a <=64-word bitset so domain narrowings update words directly without iterating dead
// tuples, and checks remaining supports through per-value residue words and small-table direct collection.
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
    private var valWordOffsets = IntArray(0)
    private var valWordIdx = IntArray(0)
    private var valWordMask = LongArray(0)
    private var residuePair = IntArray(0)
    private var writeCursor = IntArray(0)
    private var wordCount = 0

    // Reversible state restored by tableTrail on state.undoTo.
    private var tupleAlive = LongArray(0)
    private var activeWordsMask = 0L
    private var synced = false
    private val syncedDomains = arrayOfNulls<IntDomain>(numCols)
    private val colHasUnindexed = BooleanArray(numCols)

    // Retained across non-undo pauses so an intervening propagator cannot hide words cleared before the pause.
    private var pendingDirtyWords = 0L
    private var pendingOnlyChangedCol = -1

    // Undo frames pushed onto state.undo.revTrail.
    private val undoSynced = IntArrayList()
    private val undoActiveMask = LongArrayList()
    private val undoAlive = ArrayList<LongArray>()
    private val undoDomains = ArrayList<Array<IntDomain?>?>()
    private val undoUnindexed = ArrayList<BooleanArray>()
    private val tableTrail = object : Trailed {
        override fun restore() {
            restoreFrame()
        }
    }

    // Scratch buffers and resumable cursor state across finite work grants.
    private var scratchMask = LongArray(0)
    private var smallMark = IntArray(0)
    private var smallMarkGen = 0
    private var smallStarted = false
    private var smallWordMask = 0L
    private var smallBits = 0L
    private var smallWord = 0
    private var smallCollected = false
    private val smallColMin = LongArray(numCols)
    private val smallColMax = LongArray(numCols)
    private val smallColCount = IntArray(numCols)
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
    private var cursorPair = -1
    private var cursorWordMask = 0L
    private var removedSoFar = 0L
    private var targetRemoved = 0L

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
                if (v < colMinVal[c]) colMinVal[c] = v
                if (v > colMaxVal[c]) colMaxVal[c] = v
            } else if (lastWords[c][localId] != w) {
                lastWords[c][localId] = w
                pairs[c][localId] = pairs[c][localId] + 1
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
        val pairs = checkNotNull(colWordPairs)
        var offset = 0
        for (c in 0 until numCols) {
            colValStart[c] = offset
            offset += values[c].size
        }
        colValStart[numCols] = offset
        val totalVals = offset
        valValue = LongArray(totalVals)
        valWordOffsets = IntArray(totalVals + 1)
        var pairOffset = 0
        for (c in 0 until numCols) {
            val base = colValStart[c]
            val cValues = values[c]
            val cPairs = pairs[c]
            for (i in 0 until cValues.size) {
                val vid = base + i
                valValue[vid] = cValues[i]
                valWordOffsets[vid] = pairOffset
                pairOffset += cPairs[i]
            }
        }
        valWordOffsets[totalVals] = pairOffset
        valWordIdx = IntArray(pairOffset)
        valWordMask = LongArray(pairOffset)
        residuePair = IntArray(totalVals) { valWordOffsets[it] }
        smallMark = IntArray(totalVals)
        writeCursor = valWordOffsets.copyOf(totalVals)
        releaseBuildBuffers()
    }

    private fun finishIndexSetup() {
        wordCount = (tupleCount + 63) ushr 6
        tupleAlive = LongArray(wordCount) { fullWord(it) }
        activeWordsMask = if (wordCount == 64) -1L else (1L shl wordCount) - 1L
        scratchMask = LongArray(wordCount)
        writeCursor = IntArray(0)
        indexed = true
    }

    private fun fullWord(w: Int): Long {
        val remaining = tupleCount - (w shl 6)
        return if (remaining >= 64) -1L else (1L shl remaining) - 1L
    }

    private fun releaseBuildBuffers() {
        colValValues = null
        colLastWord = null
        colWordPairs = null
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
        colHasUnindexed.fill(false)
        pendingDirtyWords = 0L
        pendingOnlyChangedCol = -2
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
        cursorPair = -1
        smallStarted = false
        smallCollected = false
        if (!synced) {
            filterPhase = CT_INIT_KILL
            pendingOnlyChangedCol = -2
        } else {
            filterPhase = CT_DELTA
            if (pendingDirtyWords != 0L) pendingOnlyChangedCol = -2 else pendingOnlyChangedCol = -1
        }
    }

    private fun runFilter(state: PropagationState, limit: Int): Boolean {
        if (filterPhase == CT_INIT_KILL) {
            if (!runInitialKill(state)) return false
            filterPhase = CT_PRUNE
            startPrune()
        }
        if (filterPhase == CT_DELTA) {
            if (!runDelta(state)) return false
            if (pendingDirtyWords == 0L) {
                completeSync(state)
                return true
            }
            filterPhase = CT_PRUNE
            startPrune()
        }
        if (!runPrune(state, limit)) return false
        completeSync(state)
        return true
    }

    private fun completeSync(state: PropagationState) {
        synced = true
        for (c in 0 until numCols) syncedDomains[c] = state.intDomains[variables[c]]
        pendingDirtyWords = 0L
        pendingOnlyChangedCol = -1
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
                    if (dom.valueCount < (colValues / 2).toLong()) {
                        startPlus(dom)
                    } else {
                        cursorVid = start
                        cursorPair = -1
                        colStep = STEP_SCAN_COL
                    }
                }
                val ok = if (colStep == STEP_SCAN_COL) {
                    runScanCol(state, colIdx, dom)
                } else {
                    runPlus(state, colIdx, dom)
                }
                if (!ok) return false
            }
            colIdx++
            colStep = STEP_START
            cursorPair = -1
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
                    chooseDeltaStrategy(colIdx, prev, curr)
                }
                val ok = when (colStep) {
                    STEP_SCAN_COL -> runScanCol(state, colIdx, curr)
                    STEP_PLUS_BUILD, STEP_PLUS_INTERSECT -> runPlus(state, colIdx, curr)
                    STEP_MINUS_LOW, STEP_MINUS_HIGH, STEP_MINUS_INT -> runMinus(state, colIdx, prev, curr)
                    else -> true
                }
                if (!ok) return false
            }
            colIdx++
            colStep = STEP_START
            cursorPair = -1
        }
        return activeWordsMask != 0L
    }

    private fun chooseDeltaStrategy(col: Int, prev: IntDomain, curr: IntDomain) {
        val colValues = (colValStart[col + 1] - colValStart[col]).toLong()
        cursorPair = -1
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
            else -> {
                cursorVal = prev.higher(curr.min)
                STEP_MINUS_INT
            }
        }
    }

    private fun startPlus(dom: IntDomain) {
        var mask = activeWordsMask
        while (mask != 0L) {
            val w = mask.countTrailingZeroBits()
            scratchMask[w] = 0L
            mask = mask and (mask - 1L)
        }
        cursorVal = dom.min
        cursorPair = -1
        colStep = STEP_PLUS_BUILD
    }

    private fun runPlus(state: PropagationState, col: Int, dom: IntDomain): Boolean {
        if (colStep == STEP_PLUS_BUILD) {
            val map = valToId[col]
            val start = colValStart[col]
            while (true) {
                val v = cursorVal
                if (cursorPair < 0) {
                    state.checkFiniteWork()
                    val localId = map.getOrDefault(v, -1)
                    if (localId >= 0) {
                        val vid = start + localId
                        cursorVid = vid
                        cursorPair = valWordOffsets[vid]
                    }
                }
                if (cursorPair >= 0) {
                    val pEnd = valWordOffsets[cursorVid + 1]
                    while (cursorPair < pEnd) {
                        state.checkFiniteWork()
                        val p = cursorPair++
                        val w = valWordIdx[p]
                        if (((activeWordsMask ushr w) and 1L) != 0L) {
                            scratchMask[w] = scratchMask[w] or valWordMask[p]
                        }
                    }
                    cursorPair = -1
                }
                if (v == dom.max) break
                cursorVal = dom.higher(v)
            }
            cursorWordMask = activeWordsMask
            colStep = STEP_PLUS_INTERSECT
        }
        while (cursorWordMask != 0L) {
            state.checkFiniteWork()
            val bit = cursorWordMask and -cursorWordMask
            val w = bit.countTrailingZeroBits()
            cursorWordMask = cursorWordMask and bit.inv()
            val oldW = tupleAlive[w]
            val newW = oldW and scratchMask[w]
            if (newW != oldW) {
                tupleAlive[w] = newW
                pendingDirtyWords = pendingDirtyWords or bit
                if (newW == 0L) {
                    activeWordsMask = activeWordsMask and bit.inv()
                    if (activeWordsMask == 0L) return false
                }
            }
        }
        return activeWordsMask != 0L
    }

    private fun runScanCol(state: PropagationState, col: Int, dom: IntDomain): Boolean {
        val end = colValStart[col + 1]
        while (cursorVid < end) {
            val vid = cursorVid
            if (cursorPair < 0) state.checkFiniteWork()
            if (cursorPair >= 0 || valValue[vid] !in dom) {
                if (!clearVidWords(state, vid)) return false
            }
            cursorVid = vid + 1
        }
        return activeWordsMask != 0L
    }

    private fun runMinus(state: PropagationState, col: Int, prev: IntDomain, curr: IntDomain): Boolean {
        if (colStep == STEP_MINUS_LOW) {
            while (cursorVal < curr.min) {
                if (!clearValue(state, col, cursorVal)) return false
                removedSoFar++
                cursorVal = prev.higher(cursorVal)
            }
            colStep = when {
                prev.max > curr.max -> {
                    cursorVal = prev.max
                    STEP_MINUS_HIGH
                }
                removedSoFar < targetRemoved -> {
                    cursorVal = prev.higher(curr.min)
                    STEP_MINUS_INT
                }
                else -> return activeWordsMask != 0L
            }
        }
        if (colStep == STEP_MINUS_HIGH) {
            while (cursorVal > curr.max) {
                if (!clearValue(state, col, cursorVal)) return false
                removedSoFar++
                cursorVal = prev.lower(cursorVal)
            }
            if (removedSoFar >= targetRemoved) return activeWordsMask != 0L
            cursorVal = prev.higher(curr.min)
            colStep = STEP_MINUS_INT
        }
        while (removedSoFar < targetRemoved && cursorVal < curr.max) {
            if (cursorPair < 0) state.checkFiniteWork()
            if (cursorPair >= 0 || cursorVal !in curr) {
                if (!clearValue(state, col, cursorVal)) return false
                removedSoFar++
            }
            cursorVal = prev.higher(cursorVal)
        }
        return activeWordsMask != 0L
    }

    private fun clearValue(state: PropagationState, col: Int, value: Long): Boolean {
        if (cursorPair < 0) {
            state.checkFiniteWork()
            val localId = valToId[col].getOrDefault(value, -1)
            if (localId < 0) return true
            cursorVid = colValStart[col] + localId
        }
        return clearVidWords(state, cursorVid)
    }

    private fun clearVidWords(state: PropagationState, vid: Int): Boolean {
        if (cursorPair < 0) cursorPair = valWordOffsets[vid]
        val pEnd = valWordOffsets[vid + 1]
        while (cursorPair < pEnd) {
            state.checkFiniteWork()
            val p = cursorPair++
            val w = valWordIdx[p]
            val oldW = tupleAlive[w]
            if (oldW != 0L) {
                val newW = oldW and valWordMask[p].inv()
                if (newW != oldW) {
                    val bit = 1L shl w
                    tupleAlive[w] = newW
                    pendingDirtyWords = pendingDirtyWords or bit
                    if (newW == 0L) {
                        activeWordsMask = activeWordsMask and bit.inv()
                        if (activeWordsMask == 0L) return false
                    }
                }
            }
        }
        cursorPair = -1
        return true
    }

    private fun startPrune() {
        pruneCol = 0
        pruneSubPhase = PRUNE_SCAN_RESIDUES
        smallStarted = false
        smallCollected = false
        resetPruneCol()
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
    }

    private fun countLiveTuplesUpTo(cap: Int): Int {
        var total = 0
        var mask = activeWordsMask
        while (mask != 0L) {
            val w = mask.countTrailingZeroBits()
            total += tupleAlive[w].countOneBits()
            if (total > cap) return total
            mask = mask and (mask - 1L)
        }
        return total
    }

    private fun collectSmallLiveTuples(state: PropagationState) {
        if (smallCollected) return
        if (!smallStarted) {
            if (++smallMarkGen == 0) {
                smallMark.fill(0)
                smallMarkGen = 1
            }
            smallColMin.fill(Long.MAX_VALUE)
            smallColMax.fill(Long.MIN_VALUE)
            smallColCount.fill(0)
            smallWordMask = activeWordsMask
            smallBits = 0L
            smallStarted = true
        }
        val gen = smallMarkGen
        while (smallBits != 0L || smallWordMask != 0L) {
            if (smallBits == 0L) {
                val w = smallWordMask.countTrailingZeroBits()
                smallWordMask = smallWordMask and (smallWordMask - 1L)
                smallWord = w
                smallBits = tupleAlive[w]
                if (smallBits == 0L) continue
            }
            state.checkFiniteWork()
            val t = (smallWord shl 6) + smallBits.countTrailingZeroBits()
            smallBits = smallBits and (smallBits - 1L)
            val base = t * numCols
            for (c in 0 until numCols) {
                val vid = tupleValId[base + c]
                if (smallMark[vid] != gen) {
                    smallMark[vid] = gen
                    smallColCount[c]++
                    val v = valValue[vid]
                    if (v < smallColMin[c]) smallColMin[c] = v
                    if (v > smallColMax[c]) smallColMax[c] = v
                }
            }
        }
        smallStarted = false
        smallCollected = true
    }

    private fun runPrune(state: PropagationState, limit: Int): Boolean {
        if (activeWordsMask == 0L) return false
        val useSmall = smallCollected || smallStarted ||
            countLiveTuplesUpTo(DIV_MOD_SMALL_LIVE_COLLECT_MAX) <= DIV_MOD_SMALL_LIVE_COLLECT_MAX
        if (useSmall) collectSmallLiveTuples(state)
        while (pruneCol < numCols) {
            val variable = variables[pruneCol]
            val dom = state.intDomains[variable]
            val skipSelf = synced && pendingOnlyChangedCol == pruneCol && !colHasUnindexed[pruneCol]
            if (!dom.isFixed && !skipSelf) {
                val ok = if (useSmall) {
                    pruneColumnFromSmall(state, pruneCol, limit)
                } else {
                    pruneColumnFromResidues(state, pruneCol, limit)
                }
                if (!ok) return false
            } else if (!synced && dom.isFixed) {
                colHasUnindexed[pruneCol] = false
            }
            pruneCol++
            resetPruneCol()
        }
        return true
    }

    private fun pruneColumnFromSmall(state: PropagationState, col: Int, limit: Int): Boolean {
        val supported = smallColCount[col]
        if (supported == 0) return false
        val variable = variables[col]
        if (pruneSubPhase == PRUNE_SCAN_RESIDUES) {
            val dom = state.intDomains[variable]
            if (dom.valueCount == supported.toLong()) {
                colHasUnindexed[col] = false
                return true
            }
            val reason = ensureReason(state)
            if (!state.tightenIntMin(variable, smallColMin[col], reason) ||
                !state.tightenIntMax(variable, smallColMax[col], reason)
            ) {
                return false
            }
            pruneSubPhase = PRUNE_UNINDEXED
            pruneExcludeStarted = false
        }
        return excludeUnsupportedInDomain(state, col, supported, limit) { vid -> smallMark[vid] == smallMarkGen }
    }

    private fun pruneColumnFromResidues(state: PropagationState, col: Int, limit: Int): Boolean {
        val variable = variables[col]
        if (pruneSubPhase == PRUNE_SCAN_RESIDUES) {
            scanResiduesForColumn(state, col, state.intDomains[variable])
            if (pruneSupportedCount == 0) return false
            pruneSubPhase = PRUNE_APPLY
        }
        if (pruneSubPhase == PRUNE_APPLY) {
            if (!applyPruneResults(state, variable)) return false
            pruneSubPhase = PRUNE_UNINDEXED
            pruneExcludeStarted = false
        }
        val afterApply = state.intDomains[variable]
        if (afterApply.valueCount == pruneSupportedCount.toLong()) {
            colHasUnindexed[col] = false
            return true
        }
        return excludeUnsupportedInDomain(state, col, pruneSupportedCount, limit) { vid -> hasSupport(vid) }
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
                    recordSupportedValue(v)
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
                    if (hasSupport(vid)) recordSupportedValue(v) else toExclude.add(v)
                }
                pruneVid = vid + 1
            }
        }
    }

    private fun recordSupportedValue(v: Long) {
        pruneSupportedCount++
        if (v < pruneMin) pruneMin = v
        if (v > pruneMax) pruneMax = v
    }

    private fun applyPruneResults(state: PropagationState, variable: Int): Boolean {
        val dom = state.intDomains[variable]
        val needTighten = pruneMin > dom.min || pruneMax < dom.max
        if (!needTighten && toExclude.size == 0) return true
        val reason = ensureReason(state)
        if (needTighten && (!state.tightenIntMin(variable, pruneMin, reason) ||
                !state.tightenIntMax(variable, pruneMax, reason))
        ) {
            return false
        }
        val afterBounds = state.intDomains[variable]
        if (toExclude.size > 0 && afterBounds.valueCount > pruneSupportedCount.toLong()) {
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

    private inline fun excludeUnsupportedInDomain(
        state: PropagationState,
        col: Int,
        supportedCount: Int,
        limit: Int,
        isSupported: (Int) -> Boolean,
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
            if (localId < 0 || !isSupported(start + localId)) toExclude.add(value)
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
        val r = residuePair[vid]
        if ((tupleAlive[valWordIdx[r]] and valWordMask[r]) != 0L) return true
        val pStart = valWordOffsets[vid]
        val pEnd = valWordOffsets[vid + 1]
        for (p in pStart until pEnd) {
            if (p != r && (tupleAlive[valWordIdx[p]] and valWordMask[p]) != 0L) {
                residuePair[vid] = p
                return true
            }
        }
        return false
    }

    private fun ensureReason(state: PropagationState): IntArray? {
        if (!filterReasonReady) {
            filterReason = when {
                state.currentLevel == 0 -> null
                state.undoLogging && filterFactorId in 0 until state.totalFactorCount ->
                    state.lazyReason(emptyIntArray(), filterFactorId)
                else -> collectHoleAndBoundAntecedents(state, roles)
            }
            filterReasonReady = true
        }
        return filterReason
    }

    private fun logUndoFrame(state: PropagationState) {
        undoSynced.add(if (synced) 1 else 0)
        undoActiveMask.add(activeWordsMask)
        undoAlive.add(tupleAlive.copyOf())
        undoDomains.add(if (synced) syncedDomains.copyOf() else null)
        undoUnindexed.add(colHasUnindexed.copyOf())
        state.logReversible(tableTrail)
    }

    private fun restoreFrame() {
        val last = undoSynced.size - 1
        val wasSynced = undoSynced[last] == 1
        val prevActive = undoActiveMask[last]
        val prevAlive = undoAlive.removeAt(last)
        val prevDomains = undoDomains.removeAt(last)
        val prevUnindexed = undoUnindexed.removeAt(last)
        undoSynced.truncateTo(last)
        undoActiveMask.truncateTo(last)
        prevAlive.copyInto(tupleAlive)
        activeWordsMask = prevActive
        synced = wasSynced
        if (prevDomains != null) prevDomains.copyInto(syncedDomains) else syncedDomains.fill(null)
        prevUnindexed.copyInto(colHasUnindexed)
        pendingDirtyWords = 0L
        pendingOnlyChangedCol = -1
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
        smallStarted = false
        smallCollected = false
        toExclude.clear()
    }
}
