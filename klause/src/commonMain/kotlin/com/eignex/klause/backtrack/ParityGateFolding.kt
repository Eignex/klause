package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

// Compact buffer of active unassigned clauses (width 2..maxWidth) using local variable ids 0 until activeVarCount.
// Tracks per-variable polarity counts on width>=4 clauses for plain wide-XOR pre-filtering and caps retained bytes.
internal class ParityClauseBuffer(private val maxBytes: Long) {
    private val varToLocal = MutableIntIntMap(64)
    val localToVar = IntArrayList()
    val lits = IntArrayList()
    val offsets = IntArrayList().apply { add(0) }
    val widePosCount = IntArrayList()
    val wideNegCount = IntArrayList()
    var hasWideClauses: Boolean = false
        private set
    var overflowed: Boolean = false
        private set
    private var usedBytes: Long = 0L

    val activeVarCount: Int get() = localToVar.size
    val clauseCount: Int get() = offsets.size - 1

    fun addSortedGlobalClause(sortedGlobalLits: IntArray, width: Int, localScratch: IntArray) {
        if (overflowed) return
        val addBytes = (width.toLong() * 2L + 2L) * Int.SIZE_BYTES
        if (usedBytes + addBytes > maxBytes) {
            overflowed = true
            return
        }
        val trackWide = width >= 4
        if (trackWide) hasWideClauses = true
        for (i in 0 until width) {
            val gLit = sortedGlobalLits[i]
            val localVar = intern(Lit.variable(gLit))
            val pos = Lit.isPositive(gLit)
            localScratch[i] = Lit.make(localVar, pos)
            if (trackWide) {
                if (pos) widePosCount[localVar] = widePosCount[localVar] + 1
                else wideNegCount[localVar] = wideNegCount[localVar] + 1
            }
        }
        sortByVar(localScratch, width)
        for (i in 0 until width) lits.add(localScratch[i])
        offsets.add(lits.size)
        usedBytes += addBytes
    }

    fun recordPlainWideCubes(
        wideTable: WideParityCubeTable,
        budget: InprocessingBudget,
    ): Boolean {
        if (!hasWideClauses) return true
        val globalLits = IntArray(PARITY_MAX_CUBE_WIDTH)
        val colsScratch = IntArray(PARITY_MAX_CUBE_WIDTH)
        for (cid in 0 until clauseCount) {
            val start = offsets[cid]
            val end = offsets[cid + 1]
            val width = end - start
            if (width < 4) continue
            if (!budget.visit(1)) return false
            if (!meetsPlainWideDegree(start, end, 1 shl (width - 2))) continue
            for (i in 0 until width) {
                val localLit = lits[start + i]
                globalLits[i] = Lit.make(localToVar[Lit.variable(localLit)], Lit.isPositive(localLit))
            }
            sortByVar(globalLits, width)
            var forbidden = 0
            for (i in 0 until width) {
                val lit = globalLits[i]
                colsScratch[i] = Lit.variable(lit)
                if (!Lit.isPositive(lit)) forbidden = forbidden or (1 shl i)
            }
            if (!wideTable.record(colsScratch, width, forbidden, budget)) return false
        }
        return true
    }

    private fun meetsPlainWideDegree(start: Int, end: Int, minDeg: Int): Boolean {
        for (i in start until end) {
            val lv = Lit.variable(lits[i])
            if (widePosCount[lv] < minDeg || wideNegCount[lv] < minDeg) return false
        }
        return true
    }

    private fun intern(globalVar: Int): Int {
        val existing = varToLocal.getOrDefault(globalVar, -1)
        if (existing >= 0) return existing
        val id = localToVar.size
        localToVar.add(globalVar)
        widePosCount.add(0)
        wideNegCount.add(0)
        varToLocal.put(globalVar, id)
        return id
    }
}

private fun sortByVar(lits: IntArray, width: Int) {
    for (i in 1 until width) {
        val cur = lits[i]
        val curVar = Lit.variable(cur)
        var j = i - 1
        while (j >= 0 && Lit.variable(lits[j]) > curVar) {
            lits[j + 1] = lits[j]
            j--
        }
        lits[j + 1] = cur
    }
}

internal enum class ParityFoldOutcome {
    Stopped,
    Partial,
    Complete,
}

// Discovers 2-literal conjunction gates g = (l1 && l2) camouflaging XOR clauses (whether un-subsumed,
// partially subsumed, or fully subsumed), folds clauses over those gates via exact 4-bit truth-table masks,
// and records the folded clauses into the parity cube tables. Every folded clause is a sound consequence
// under g := (l1 && l2).
internal class ParityGateFolder(
    private val buffer: ParityClauseBuffer,
    private val maxWidth: Int,
    private val scratchLimit: Long,
) {
    private val initialClauseCount = buffer.clauseCount
    private val activeVars = buffer.activeVarCount

    private val workLits = IntArrayList()
    private val workOffsets = IntArrayList()
    private var clauseAlive = BooleanArray(0)
    private var clauseStamp = IntArray(0)
    private var currentStamp = 0

    private val remTable = RemainderMaskTable()

    fun foldAndRecord(
        binaryTernary: ParityCubeTable,
        wide: WideParityCubeTable?,
        rowsBuilder: ExtractedRowsBuilder,
        directPins: IntArrayList,
        zeroGates: IntArrayList,
        budget: InprocessingBudget,
    ): ParityFoldOutcome {
        if (initialClauseCount < 3 || activeVars < 2) return ParityFoldOutcome.Complete
        val occBytes = activeVars.toLong() * 2L * Int.SIZE_BYTES * 2L +
            buffer.lits.size.toLong() * Int.SIZE_BYTES
        if (occBytes > scratchLimit / 2L) return ParityFoldOutcome.Complete
        if (!budget.visit(initialClauseCount)) return ParityFoldOutcome.Stopped

        val litOccStart = IntArray(activeVars * 2 + 1)
        val hasWidthGe3 = BooleanArray(activeVars * 2)
        val litOcc = buildInitialOccurrenceIndex(litOccStart, hasWidthGe3)
        val testedPairs = LongHashSet()
        val ctx = FoldingContext(binaryTernary, wide, rowsBuilder, directPins, zeroGates, budget)

        val priority = discoverPriorityCandidates(litOccStart, litOcc, hasWidthGe3, testedPairs, budget)
            ?: return ParityFoldOutcome.Stopped
        val priorityCols = if (priority.isNotEmpty()) {
            val cols = registerGates(priority, rowsBuilder)
            if (!applyFolding(priority, cols, ctx)) return ParityFoldOutcome.Stopped
            if (!hasLiveWideClause()) return ParityFoldOutcome.Complete
            cols
        } else {
            IntArray(0)
        }

        val hasPreexistingRows = binaryTernary.hasCompleteCube ||
            (wide?.hasCompleteCube == true) ||
            directPins.size > 0
        val tier2StopSpent = if (hasPreexistingRows) {
            budget.spent + maxOf(1L, budget.remaining / 2L)
        } else {
            Long.MAX_VALUE
        }
        val extra = ArrayList<GateCandidate>()
        val outcome = discoverRemainingCandidates(
            litOccStart, litOcc, testedPairs, priority.isNotEmpty(), tier2StopSpent, extra, budget,
        )
        if (outcome == ParityFoldOutcome.Stopped) return ParityFoldOutcome.Stopped
        if (extra.isNotEmpty()) {
            val extraCols = registerGates(extra, rowsBuilder)
            if (!foldExtraCandidates(priority, priorityCols, extra, extraCols, ctx)) {
                return ParityFoldOutcome.Stopped
            }
        }
        return outcome
    }

    private fun registerGates(candidates: List<GateCandidate>, rowsBuilder: ExtractedRowsBuilder): IntArray =
        IntArray(candidates.size) { gi ->
            val c = candidates[gi]
            val lit1 = Lit.make(buffer.localToVar[c.lo], (c.polarity and 2) != 0)
            val lit2 = Lit.make(buffer.localToVar[c.hi], (c.polarity and 1) != 0)
            rowsBuilder.registerGate(lit1, lit2)
        }

    private fun foldExtraCandidates(
        priority: List<GateCandidate>,
        priorityCols: IntArray,
        extra: List<GateCandidate>,
        extraCols: IntArray,
        ctx: FoldingContext,
    ): Boolean {
        if (priority.isEmpty()) return applyFolding(extra, extraCols, ctx)
        val combined = ArrayList<GateCandidate>(priority.size + extra.size)
        combined.addAll(priority)
        combined.addAll(extra)
        val combinedCols = IntArray(combined.size) { i ->
            if (i < priorityCols.size) priorityCols[i] else extraCols[i - priorityCols.size]
        }
        return applyFolding(combined, combinedCols, ctx)
    }

    private fun hasLiveWideClause(): Boolean {
        val count = workOffsets.size - 1
        for (cid in 0 until count) {
            if (clauseAlive[cid] && workOffsets[cid + 1] - workOffsets[cid] >= 4) return true
        }
        return false
    }

    private fun hasBothPolarities(localVar: Int, litOccStart: IntArray): Boolean {
        val posLit = localVar shl 1
        return litOccStart[posLit + 1] > litOccStart[posLit] &&
            litOccStart[posLit + 2] > litOccStart[posLit + 1]
    }

    private fun buildInitialOccurrenceIndex(litOccStart: IntArray, hasWidthGe3: BooleanArray): IntArray {
        for (cid in 0 until initialClauseCount) {
            val start = buffer.offsets[cid]
            val end = buffer.offsets[cid + 1]
            val wide3 = end - start >= 3
            for (i in start until end) {
                val lit = buffer.lits[i]
                litOccStart[lit + 1]++
                if (wide3) hasWidthGe3[lit] = true
            }
        }
        for (lit in 1 until litOccStart.size) litOccStart[lit] += litOccStart[lit - 1]
        val litOcc = IntArray(litOccStart[activeVars * 2])
        val cursor = litOccStart.copyOf(activeVars * 2)
        for (cid in 0 until initialClauseCount) {
            val start = buffer.offsets[cid]
            val end = buffer.offsets[cid + 1]
            for (i in start until end) {
                val lit = buffer.lits[i]
                litOcc[cursor[lit]++] = cid
            }
        }
        return litOcc
    }

    private fun discoverPriorityCandidates(
        litOccStart: IntArray,
        litOcc: IntArray,
        hasWidthGe3: BooleanArray,
        testedPairs: LongHashSet,
        budget: InprocessingBudget,
    ): List<GateCandidate>? {
        val coCounts = IntArray(activeVars)
        val coVars = IntArrayList()
        val touched = IntArrayList()
        clauseStamp = IntArray(initialClauseCount)
        val candidates = ArrayList<GateCandidate>()

        for (litA in 0 until activeVars * 2) {
            if (!budget.visit(1)) return null
            if (!hasWidthGe3[litA] || litOccStart[(litA xor 1) + 1] == litOccStart[litA xor 1]) continue
            val u = Lit.variable(litA)
            val sampled = collectCooccurrences(litA, u, litOccStart, litOcc, coCounts, coVars, budget)
            if (sampled < 0) return null
            val threshold = if (sampled == 1) 1 else maxOf(2, (sampled + 1) / 2)
            for (i in 0 until coVars.size) {
                val v = coVars[i]
                val count = coCounts[v]
                coCounts[v] = 0
                if (count < threshold || !hasBothPolarities(v, litOccStart)) continue
                val lo = minOf(u, v)
                val hi = maxOf(u, v)
                if (!testedPairs.add((lo.toLong() shl 32) or hi.toLong())) continue
                val candidate = evaluateInitialPair(lo, hi, litOccStart, litOcc, touched, budget)
                if (budget.stopped()) return null
                if (candidate != null) candidates.add(candidate)
            }
            coVars.clear()
        }
        sortCandidates(candidates)
        return candidates
    }

    private fun sortCandidates(candidates: ArrayList<GateCandidate>) {
        candidates.sortWith(
            compareByDescending<GateCandidate> { it.score }
                .thenBy { it.lo }
                .thenBy { it.hi }
                .thenBy { it.polarity },
        )
    }

    // Evaluates all untested co-occurring pairs in descending (wideCoCount, totalCoCount) priority order,
    // funded directly from the work budget so unrelated clauses never permanently exclude a recoverable gate.
    @Suppress("LongParameterList")
    private fun discoverRemainingCandidates(
        litOccStart: IntArray,
        litOcc: IntArray,
        testedPairs: LongHashSet,
        useWorkClauses: Boolean,
        tier2StopSpent: Long,
        out: ArrayList<GateCandidate>,
        budget: InprocessingBudget,
    ): ParityFoldOutcome {
        val pairs = PairPriorityQueue(
            maxPairs = ((scratchLimit / 4L) / 64L).coerceIn(0L, Int.MAX_VALUE.toLong()).toInt(),
        )
        val collectOutcome = collectRemainingPairs(
            pairs, litOccStart, testedPairs, useWorkClauses, tier2StopSpent, budget,
        )
        if (collectOutcome == ParityFoldOutcome.Stopped) return ParityFoldOutcome.Stopped
        if (pairs.size == 0) {
            return if (collectOutcome == ParityFoldOutcome.Partial || pairs.overflowed) {
                ParityFoldOutcome.Partial
            } else {
                ParityFoldOutcome.Complete
            }
        }
        val evalOutcome = evaluatePairQueue(pairs, litOccStart, litOcc, testedPairs, tier2StopSpent, out, budget)
        if (evalOutcome == ParityFoldOutcome.Stopped) return ParityFoldOutcome.Stopped
        sortCandidates(out)
        val partial = collectOutcome == ParityFoldOutcome.Partial ||
            evalOutcome == ParityFoldOutcome.Partial ||
            pairs.overflowed
        return if (partial) ParityFoldOutcome.Partial else ParityFoldOutcome.Complete
    }

    @Suppress("LongParameterList")
    private fun collectRemainingPairs(
        pairs: PairPriorityQueue,
        litOccStart: IntArray,
        testedPairs: LongHashSet,
        useWorkClauses: Boolean,
        tier2StopSpent: Long,
        budget: InprocessingBudget,
    ): ParityFoldOutcome {
        val clauseCount = if (useWorkClauses) workOffsets.size - 1 else initialClauseCount
        val srcLits = if (useWorkClauses) workLits else buffer.lits
        val srcOffsets = if (useWorkClauses) workOffsets else buffer.offsets
        for (cid in 0 until clauseCount) {
            if (useWorkClauses && !clauseAlive[cid]) continue
            if (!budget.visit(1)) return ParityFoldOutcome.Stopped
            if (budget.spent >= tier2StopSpent) return ParityFoldOutcome.Partial
            val start = srcOffsets[cid]
            val end = srcOffsets[cid + 1]
            if (end - start < 2) continue
            if (!addClausePairs(srcLits, start, end, end - start >= 4, litOccStart, testedPairs, pairs, budget)) {
                return ParityFoldOutcome.Stopped
            }
        }
        return ParityFoldOutcome.Complete
    }

    @Suppress("LongParameterList")
    private fun addClausePairs(
        srcLits: IntArrayList,
        start: Int,
        end: Int,
        isWide: Boolean,
        litOccStart: IntArray,
        testedPairs: LongHashSet,
        pairs: PairPriorityQueue,
        budget: InprocessingBudget,
    ): Boolean {
        for (i in start until end) {
            val u = Lit.variable(srcLits[i])
            if (u >= activeVars || !hasBothPolarities(u, litOccStart)) continue
            for (j in i + 1 until end) {
                val v = Lit.variable(srcLits[j])
                if (v >= activeVars || !hasBothPolarities(v, litOccStart)) continue
                val lo = minOf(u, v)
                val hi = maxOf(u, v)
                val key = (lo.toLong() shl 32) or hi.toLong()
                if (testedPairs.contains(key)) continue
                if (!pairs.increment(key, lo, hi, isWide, budget)) return false
            }
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun evaluatePairQueue(
        pairs: PairPriorityQueue,
        litOccStart: IntArray,
        litOcc: IntArray,
        testedPairs: LongHashSet,
        tier2StopSpent: Long,
        out: ArrayList<GateCandidate>,
        budget: InprocessingBudget,
    ): ParityFoldOutcome {
        if (!pairs.buildHeap(budget)) return ParityFoldOutcome.Stopped
        val touched = IntArrayList()
        while (pairs.heapSize > 0) {
            if (budget.spent >= tier2StopSpent) return ParityFoldOutcome.Partial
            if (!budget.visit(1)) return ParityFoldOutcome.Stopped
            val top = pairs.popMax()
            val lo = pairs.loAt(top)
            val hi = pairs.hiAt(top)
            testedPairs.add((lo.toLong() shl 32) or hi.toLong())
            val candidate = evaluateInitialPair(lo, hi, litOccStart, litOcc, touched, budget)
            if (budget.stopped()) return ParityFoldOutcome.Stopped
            if (candidate != null) out.add(candidate)
        }
        return ParityFoldOutcome.Complete
    }

    private fun collectCooccurrences(
        litA: Int,
        u: Int,
        litOccStart: IntArray,
        litOcc: IntArray,
        coCounts: IntArray,
        coVars: IntArrayList,
        budget: InprocessingBudget,
    ): Int {
        var sampled = 0
        for (oi in litOccStart[litA] until litOccStart[litA + 1]) {
            val cid = litOcc[oi]
            val cStart = buffer.offsets[cid]
            val cEnd = buffer.offsets[cid + 1]
            if (cEnd - cStart < 3) continue
            if (!budget.visit(1)) return -1
            sampled++
            for (ci in cStart until cEnd) {
                val v = Lit.variable(buffer.lits[ci])
                if (v == u) continue
                if (coCounts[v] == 0) coVars.add(v)
                coCounts[v]++
            }
        }
        return sampled
    }

    private fun evaluateInitialPair(
        lo: Int,
        hi: Int,
        litOccStart: IntArray,
        litOcc: IntArray,
        touched: IntArrayList,
        budget: InprocessingBudget,
    ): GateCandidate? {
        touched.clear()
        val stamp = nextStamp(initialClauseCount)
        collectPairClauses(lo, litOccStart, litOcc, stamp, touched)
        collectPairClauses(hi, litOccStart, litOcc, stamp, touched)
        if (touched.size < 2) return null

        if (!remTable.reset(touched.size, budget)) return null
        val remBuf = IntArray(maxWidth)
        for (i in 0 until touched.size) {
            if (!budget.visit(1)) return null
            val cid = touched[i]
            val start = buffer.offsets[cid]
            val end = buffer.offsets[cid + 1]
            val packed = extractRemainderBits(buffer.lits, start, end, lo, hi, remBuf)
            remTable.record(remBuf, packed ushr 16, packed and 0xF, (packed ushr 4) and 0xF, hasNew = true)
        }
        return selectBestPolarity(lo, hi, budget)
    }

    private fun collectPairClauses(
        localVar: Int,
        litOccStart: IntArray,
        litOcc: IntArray,
        stamp: Int,
        out: IntArrayList,
    ) {
        for (sign in 0..1) {
            val lit = (localVar shl 1) or sign
            for (i in litOccStart[lit] until litOccStart[lit + 1]) {
                val cid = litOcc[i]
                if (clauseStamp[cid] != stamp) {
                    clauseStamp[cid] = stamp
                    out.add(cid)
                }
            }
        }
    }

    private fun selectBestPolarity(lo: Int, hi: Int, budget: InprocessingBudget): GateCandidate? {
        var bestP = -1
        var bestMin = 0
        var bestSum = 0
        for (p in 0..3) {
            val negBit = 1 shl p
            val posBits = 0xF xor negBit
            var posCount = 0
            var negCount = 0
            for (id in 0 until remTable.entryCount) {
                val raw = remTable.masks[id].toInt() and 0xF
                val packed = effectivePosMask(id, raw, posBits, budget)
                if (packed < 0) return null
                val effPos = packed and 0xF
                if ((effPos and posBits) == posBits) posCount++
                if ((remTable.bothBits[id].toInt() and negBit) != 0) negCount++
            }
            if (posCount == 0 || negCount == 0) continue
            val minSide = minOf(posCount, negCount)
            val sum = posCount + negCount
            if (minSide > bestMin || (minSide == bestMin && sum > bestSum)) {
                bestP = p
                bestMin = minSide
                bestSum = sum
            }
        }
        return if (bestP >= 0) GateCandidate(lo, hi, bestP, bestSum) else null
    }

    // Weakens shorter subset remainders R' into partially covered remainders R (R' subset of R):
    // any clause (R' | X) implies (R | X), recovering partially-subsumed multi-gate clauses.
    // Bit 4 (0x10) is set when a newly added subset contributed; returns -1 if the work budget stops.
    private fun effectivePosMask(id: Int, rawMask: Int, posBits: Int, budget: InprocessingBudget): Int {
        var mask = rawMask and posBits
        if (mask == 0 || mask == posBits) return rawMask
        val supLen = remTable.lengths[id]
        if (supLen < 2) return rawMask
        val supStart = remTable.offsets[id]
        var subsetNew = false
        var scanned = 0
        for (sub in 0 until remTable.entryCount) {
            if ((++scanned and 15) == 0 && !budget.visit(1)) return -1
            if (sub == id) continue
            val subLen = remTable.lengths[sub]
            if (subLen >= supLen) continue
            val subPos = remTable.masks[sub].toInt() and posBits
            if ((subPos and mask.inv()) == 0) continue
            if (!budget.visit(1)) return -1
            if (isSortedSubset(remTable.pool, remTable.offsets[sub], subLen, supStart, supLen)) {
                mask = mask or subPos
                if (remTable.hasNew[sub]) subsetNew = true
                if (mask == posBits) break
            }
        }
        return (rawMask or mask) or if (subsetNew) 0x10 else 0
    }

    private fun isSortedSubset(pool: IntArray, subStart: Int, subLen: Int, supStart: Int, supLen: Int): Boolean {
        var i = 0
        var j = 0
        while (i < subLen && j < supLen) {
            val a = pool[subStart + i]
            val b = pool[supStart + j]
            if (a == b) {
                i++
                j++
            } else if (a > b) {
                j++
            } else {
                return false
            }
        }
        return i == subLen
    }

    private fun applyFolding(
        candidates: List<GateCandidate>,
        globalGateCols: IntArray,
        ctx: FoldingContext,
    ): Boolean {
        val varGateCount = IntArray(activeVars)
        for (c in candidates) {
            varGateCount[c.lo]++
            varGateCount[c.hi]++
        }
        val varOcc = initWorkStore(varGateCount, ctx.budget) ?: return false

        val gateCount = candidates.size
        val localGateCols = IntArray(gateCount)
        val gateExclusive = BooleanArray(gateCount)
        val varHasExclusiveGate = BooleanArray(activeVars)
        val varToGates = arrayOfNulls<IntArrayList>(activeVars)
        for (gi in 0 until gateCount) {
            val c = candidates[gi]
            localGateCols[gi] = activeVars + gi
            val exclusive = varGateCount[c.lo] == 1 && varGateCount[c.hi] == 1
            gateExclusive[gi] = exclusive
            if (exclusive) {
                varHasExclusiveGate[c.lo] = true
                varHasExclusiveGate[c.hi] = true
            }
            (varToGates[c.lo] ?: IntArrayList().also { varToGates[c.lo] = it }).add(gi)
            (varToGates[c.hi] ?: IntArrayList().also { varToGates[c.hi] = it }).add(gi)
        }

        val state = FoldLoopState(
            maxWidth, scratchLimit / 4L, varOcc, varToGates, varHasExclusiveGate, globalGateCols, gateCount,
        )
        for (pass in 0 until maxWidth) {
            var anyFolded = false
            for (gi in 0 until gateCount) {
                if (!state.gateDirty[gi]) continue
                state.gateDirty[gi] = false
                val folded = foldSingleGate(
                    candidates[gi], gi, localGateCols[gi], globalGateCols[gi], gateExclusive[gi],
                    pass == 0, state, ctx,
                )
                if (ctx.budget.stopped()) return false
                if (folded) anyFolded = true
            }
            if (!anyFolded) break
        }
        return true
    }

    private fun initWorkStore(varGateCount: IntArray, budget: InprocessingBudget): Array<IntArrayList?>? {
        if (!budget.visit(initialClauseCount)) return null
        workLits.clear()
        workOffsets.clear()
        workOffsets.add(0)
        for (i in 0 until buffer.lits.size) workLits.add(buffer.lits[i])
        for (cid in 1..initialClauseCount) workOffsets.add(buffer.offsets[cid])
        clauseAlive = BooleanArray(maxOf(16, initialClauseCount * 2)) { it < initialClauseCount }
        clauseStamp = IntArray(clauseAlive.size)
        currentStamp = 0

        val varOcc = arrayOfNulls<IntArrayList>(activeVars)
        for (v in 0 until activeVars) {
            if (varGateCount[v] > 0) varOcc[v] = IntArrayList()
        }
        for (cid in 0 until initialClauseCount) {
            val start = workOffsets[cid]
            val end = workOffsets[cid + 1]
            for (i in start until end) varOcc[Lit.variable(workLits[i])]?.add(cid)
        }
        return varOcc
    }

    @Suppress("LongParameterList")
    private fun foldSingleGate(
        gate: GateCandidate,
        gateIndex: Int,
        localGateCol: Int,
        globalGateCol: Int,
        exclusive: Boolean,
        firstPass: Boolean,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        val occLo = state.varOcc[gate.lo] ?: return false
        val occHi = state.varOcc[gate.hi] ?: return false
        val watermark = state.gateWatermark[gateIndex]
        state.touched.clear()
        val stamp = nextStamp(workOffsets.size - 1)
        collectLiveWorkClauses(occLo, localGateCol, stamp, state.touched)
        collectLiveWorkClauses(occHi, localGateCol, stamp, state.touched)
        if (state.touched.isEmpty()) {
            state.gateWatermark[gateIndex] = workOffsets.size - 1
            return false
        }

        if (!remTable.reset(state.touched.size, ctx.budget)) return false
        state.touchedEntries.clear()
        var hasNew = false
        for (i in 0 until state.touched.size) {
            if (!ctx.budget.visit(1)) return false
            val cid = state.touched[i]
            val start = workOffsets[cid]
            val end = workOffsets[cid + 1]
            val packed = extractRemainderBits(workLits, start, end, gate.lo, gate.hi, state.remBuf)
            val isNew = firstPass || cid >= watermark
            if (isNew) hasNew = true
            val id = remTable.record(state.remBuf, packed ushr 16, packed and 0xF, (packed ushr 4) and 0xF, isNew)
            state.touchedEntries.add(id)
        }
        if (!hasNew) {
            state.gateWatermark[gateIndex] = workOffsets.size - 1
            return false
        }

        val entryEmitted = BooleanArray(remTable.entryCount)
        val folded = emitRemaindersForGate(gate, localGateCol, globalGateCol, entryEmitted, state, ctx)
        if (ctx.budget.stopped()) return false
        state.gateWatermark[gateIndex] = workOffsets.size - 1
        if (exclusive) {
            for (i in 0 until state.touched.size) {
                val id = state.touchedEntries[i]
                if (id >= 0 && entryEmitted[id]) clauseAlive[state.touched[i]] = false
            }
        }
        return folded
    }

    private fun emitRemaindersForGate(
        gate: GateCandidate,
        localGateCol: Int,
        globalGateCol: Int,
        entryEmitted: BooleanArray,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        val negBit = 1 shl gate.polarity
        val posBits = 0xF xor negBit
        val posEmitted = BooleanArray(remTable.entryCount)
        var anyFolded = false
        for (id in 0 until remTable.entryCount) {
            val raw = remTable.masks[id].toInt() and 0xF
            val packedPos = effectivePosMask(id, raw, posBits, ctx.budget)
            if (packedPos < 0) return false
            val effPos = packedPos and 0xF
            val subsetNew = (packedPos and 0x10) != 0
            val emitPos = (effPos and posBits) == posBits
            val hasNeg = (remTable.bothBits[id].toInt() and negBit) != 0
            if (emitPos) posEmitted[id] = true
            if (!emitPos && !hasNeg) continue
            if (!remTable.hasNew[id] && !subsetNew) continue
            if (!ctx.budget.visit(1)) return false
            val posCovered = (raw and posBits) == 0 || emitPos
            if (posCovered) entryEmitted[id] = true
            val remLen = remTable.lengths[id]
            val remStart = remTable.offsets[id]
            if (emitPos && emitPositiveFold(gate, localGateCol, remStart, remLen, state, ctx)) anyFolded = true
            if (ctx.budget.stopped()) return false
            if (hasNeg && emitNegativeFold(localGateCol, globalGateCol, remStart, remLen, state, ctx)) anyFolded = true
            if (ctx.budget.stopped()) return false
        }
        if (emitGateUnionRemainders(localGateCol, posBits, posEmitted, state, ctx)) anyFolded = true
        return anyFolded
    }

    // Recovers irredundant partially-subsumed multi-gate covers such as (a|c|~z) and (b|d|~z):
    // when two un-emitted remainders R1, R2 jointly cover posBits and differ only on variables of other
    // verified gates, (R1 | A1) && (R2 | A2) soundly implies (R1 | R2 | +g).
    private fun emitGateUnionRemainders(
        localGateCol: Int,
        posBits: Int,
        posEmitted: BooleanArray,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        val partial = state.partialIds
        partial.clear()
        for (id in 0 until remTable.entryCount) {
            if (posEmitted[id]) continue
            val m = remTable.masks[id].toInt() and posBits
            if (m != 0 && m != posBits) partial.add(id)
        }
        if (partial.size < 2) return false
        var anyFolded = false
        var checked = 0
        val maxRemLen = maxWidth - 1
        val posGateLit = Lit.make(localGateCol, true)
        for (a in 0 until partial.size) {
            val i = partial[a]
            val m1 = remTable.masks[i].toInt() and posBits
            for (b in a + 1 until partial.size) {
                if ((++checked and 15) == 0 && !ctx.budget.visit(1)) return false
                val j = partial[b]
                if (!remTable.hasNew[i] && !remTable.hasNew[j]) continue
                val m2 = remTable.masks[j].toInt() and posBits
                if ((m1 or m2) != posBits) continue
                if (!ctx.budget.visit(1)) return false
                val unionLen = tryMergeGateRemainders(
                    remTable.offsets[i], remTable.lengths[i],
                    remTable.offsets[j], remTable.lengths[j],
                    state.varToGates, state.unionBuf, maxRemLen,
                )
                if (unionLen <= 0) continue
                if (tryEmitFoldedClause(state.unionBuf, 0, unionLen, posGateLit, state, ctx)) anyFolded = true
                if (ctx.budget.stopped()) return false
            }
        }
        return anyFolded
    }

    @Suppress("LongParameterList")
    private fun tryMergeGateRemainders(
        s1: Int,
        l1: Int,
        s2: Int,
        l2: Int,
        varToGates: Array<IntArrayList?>,
        out: IntArray,
        maxRemLen: Int,
    ): Int {
        val pool = remTable.pool
        var i = 0
        var j = 0
        var outLen = 0
        while (i < l1 && j < l2) {
            val a = pool[s1 + i]
            val b = pool[s2 + j]
            val va = Lit.variable(a)
            val vb = Lit.variable(b)
            when {
                va == vb -> {
                    if (a != b || outLen >= maxRemLen) return -1
                    out[outLen++] = a
                    i++
                    j++
                }
                va < vb -> {
                    if (va >= activeVars || varToGates[va] == null || outLen >= maxRemLen) return -1
                    out[outLen++] = a
                    i++
                }
                else -> {
                    if (vb >= activeVars || varToGates[vb] == null || outLen >= maxRemLen) return -1
                    out[outLen++] = b
                    j++
                }
            }
        }
        while (i < l1) {
            val a = pool[s1 + i++]
            val va = Lit.variable(a)
            if (va >= activeVars || varToGates[va] == null || outLen >= maxRemLen) return -1
            out[outLen++] = a
        }
        while (j < l2) {
            val b = pool[s2 + j++]
            val vb = Lit.variable(b)
            if (vb >= activeVars || varToGates[vb] == null || outLen >= maxRemLen) return -1
            out[outLen++] = b
        }
        return outLen
    }

    private fun emitPositiveFold(
        gate: GateCandidate,
        localGateCol: Int,
        remStart: Int,
        remLen: Int,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        if (remLen == 0) {
            ctx.directPins.add(Lit.make(buffer.localToVar[gate.lo], (gate.polarity and 2) != 0))
            ctx.directPins.add(Lit.make(buffer.localToVar[gate.hi], (gate.polarity and 1) != 0))
            return false
        }
        return tryEmitFoldedClause(remTable.pool, remStart, remLen, Lit.make(localGateCol, true), state, ctx)
    }

    private fun emitNegativeFold(
        localGateCol: Int,
        globalGateCol: Int,
        remStart: Int,
        remLen: Int,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        if (remLen == 0) {
            if (ctx.rowsBuilder.markGateAlreadyBinaryZero(globalGateCol)) {
                ctx.zeroGates.add(globalGateCol)
            }
            return false
        }
        return tryEmitFoldedClause(remTable.pool, remStart, remLen, Lit.make(localGateCol, false), state, ctx)
    }

    private fun tryEmitFoldedClause(
        remSource: IntArray,
        remStart: Int,
        remLen: Int,
        localGateLit: Int,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        if (remLen + 1 > maxWidth) return false
        val addBytes = (remLen + 2L) * Int.SIZE_BYTES
        if (state.foldedBytes + addBytes > state.maxFoldedBytes) return false
        state.foldedBytes += addBytes
        val width = remLen + 1
        for (i in 0 until remLen) state.emitLocal[i] = remSource[remStart + i]
        state.emitLocal[remLen] = localGateLit
        sortByVar(state.emitLocal, width)

        val newCid = workOffsets.size - 1
        if (newCid >= clauseAlive.size) {
            val next = clauseAlive.size * 2
            clauseAlive = clauseAlive.copyOf(next)
            clauseStamp = clauseStamp.copyOf(next)
        }
        clauseAlive[newCid] = true
        var hasUnfoldedExclusiveGate = false
        for (i in 0 until width) {
            val lit = state.emitLocal[i]
            workLits.add(lit)
            val lv = Lit.variable(lit)
            if (lv < activeVars) {
                state.varOcc[lv]?.add(newCid)
                if (state.varHasExclusiveGate[lv]) hasUnfoldedExclusiveGate = true
                state.varToGates[lv]?.let { gates ->
                    for (k in 0 until gates.size) state.gateDirty[gates[k]] = true
                }
            }
            val gCol = if (lv < activeVars) buffer.localToVar[lv] else state.globalGateCols[lv - activeVars]
            state.emitGlobal[i] = Lit.make(gCol, Lit.isPositive(lit))
        }
        workOffsets.add(workLits.size)
        if (width >= 4 && hasUnfoldedExclusiveGate) return true
        sortByVar(state.emitGlobal, width)
        return parityRecordSortedLiterals(
            state.emitGlobal, width, state.colsScratch, ctx.binaryTernary, ctx.wide, ctx.budget,
        )
    }

    private fun collectLiveWorkClauses(
        occ: IntArrayList,
        skipLocalCol: Int,
        stamp: Int,
        out: IntArrayList,
    ) {
        for (i in 0 until occ.size) {
            val cid = occ[i]
            if (!clauseAlive[cid] || clauseStamp[cid] == stamp) continue
            if (clauseContainsCol(workLits, workOffsets[cid], workOffsets[cid + 1], skipLocalCol)) continue
            clauseStamp[cid] = stamp
            out.add(cid)
        }
    }

    private fun clauseContainsCol(lits: IntArrayList, start: Int, end: Int, localCol: Int): Boolean {
        for (i in start until end) {
            if (Lit.variable(lits[i]) == localCol) return true
        }
        return false
    }

    private fun extractRemainderBits(
        lits: IntArrayList,
        start: Int,
        end: Int,
        lo: Int,
        hi: Int,
        remOut: IntArray,
    ): Int {
        var remLen = 0
        var hasLo = 0
        var hasHi = 0
        for (i in start until end) {
            val lit = lits[i]
            val v = Lit.variable(lit)
            if (v == lo) hasLo = if (Lit.isPositive(lit)) 1 else 2
            else if (v == hi) hasHi = if (Lit.isPositive(lit)) 1 else 2
            else remOut[remLen++] = lit
        }
        val bits = truthBits(hasLo, hasHi)
        val both = if (hasLo != 0 && hasHi != 0) bits else 0
        return (remLen shl 16) or (both shl 4) or bits
    }

    private fun truthBits(hasLo: Int, hasHi: Int): Int = when {
        hasLo == 1 && hasHi == 1 -> 0x1
        hasLo == 1 && hasHi == 2 -> 0x2
        hasLo == 2 && hasHi == 1 -> 0x4
        hasLo == 2 && hasHi == 2 -> 0x8
        hasLo == 1 -> 0x3
        hasLo == 2 -> 0xC
        hasHi == 1 -> 0x5
        hasHi == 2 -> 0xA
        else -> 0
    }

    private fun nextStamp(minSize: Int): Int {
        if (clauseStamp.size < minSize) {
            clauseStamp = IntArray(maxOf(minSize, clauseStamp.size * 2))
            currentStamp = 0
        }
        if (++currentStamp == Int.MAX_VALUE) {
            clauseStamp.fill(0)
            currentStamp = 1
        }
        return currentStamp
    }

    private class GateCandidate(
        val lo: Int,
        val hi: Int,
        val polarity: Int,
        val score: Int,
    )

    private class FoldingContext(
        val binaryTernary: ParityCubeTable,
        val wide: WideParityCubeTable?,
        val rowsBuilder: ExtractedRowsBuilder,
        val directPins: IntArrayList,
        val zeroGates: IntArrayList,
        val budget: InprocessingBudget,
    )

    private class FoldLoopState(
        maxWidth: Int,
        val maxFoldedBytes: Long,
        val varOcc: Array<IntArrayList?>,
        val varToGates: Array<IntArrayList?>,
        val varHasExclusiveGate: BooleanArray,
        val globalGateCols: IntArray,
        gateCount: Int,
    ) {
        var foldedBytes: Long = 0L
        val gateDirty = BooleanArray(gateCount) { true }
        val gateWatermark = IntArray(gateCount)
        val touched = IntArrayList()
        val touchedEntries = IntArrayList()
        val partialIds = IntArrayList()
        val remBuf = IntArray(maxWidth)
        val unionBuf = IntArray(maxWidth)
        val emitLocal = IntArray(maxWidth)
        val emitGlobal = IntArray(maxWidth)
        val colsScratch = IntArray(maxWidth)
    }

    // Primitive max-heap ordering untested variable pairs by (wideCoCount, totalCoCount) descending,
    // tie-breaking deterministically by (lo, hi) ascending.
    private class PairPriorityQueue(private val maxPairs: Int) {
        private val pairIndex = MutableLongIntMap()
        private val pairLo = IntArrayList()
        private val pairHi = IntArrayList()
        private val pairWide = IntArrayList()
        private val pairTotal = IntArrayList()
        private var heap = IntArray(0)
        var heapSize: Int = 0
            private set
        var overflowed: Boolean = false
            private set

        val size: Int get() = pairLo.size

        fun loAt(index: Int): Int = pairLo[index]

        fun hiAt(index: Int): Int = pairHi[index]

        fun increment(key: Long, lo: Int, hi: Int, isWide: Boolean, budget: InprocessingBudget): Boolean {
            val idx = pairIndex.getOrDefault(key, -1)
            if (idx >= 0) {
                if (isWide) pairWide[idx] = pairWide[idx] + 1
                pairTotal[idx] = pairTotal[idx] + 1
                return true
            }
            if (pairLo.size >= maxPairs) {
                overflowed = true
                return true
            }
            if (!budget.visit(1)) return false
            val newIdx = pairLo.size
            pairIndex.put(key, newIdx)
            pairLo.add(lo)
            pairHi.add(hi)
            pairWide.add(if (isWide) 1 else 0)
            pairTotal.add(1)
            return true
        }

        fun buildHeap(budget: InprocessingBudget): Boolean {
            heapSize = pairLo.size
            heap = IntArray(heapSize) { it }
            for (i in (heapSize / 2) - 1 downTo 0) {
                if ((i and 15) == 0 && !budget.visit(1)) return false
                siftDown(i)
            }
            return true
        }

        fun popMax(): Int {
            val top = heap[0]
            heapSize--
            if (heapSize > 0) {
                heap[0] = heap[heapSize]
                siftDown(0)
            }
            return top
        }

        private fun siftDown(start: Int) {
            var idx = start
            while (true) {
                val left = (idx shl 1) + 1
                if (left >= heapSize) break
                val right = left + 1
                val bestChild = if (right < heapSize && higherPriority(heap[right], heap[left])) right else left
                if (!higherPriority(heap[bestChild], heap[idx])) break
                val tmp = heap[idx]
                heap[idx] = heap[bestChild]
                heap[bestChild] = tmp
                idx = bestChild
            }
        }

        private fun higherPriority(a: Int, b: Int): Boolean {
            val wa = pairWide[a]
            val wb = pairWide[b]
            if (wa != wb) return wa > wb
            val ta = pairTotal[a]
            val tb = pairTotal[b]
            if (ta != tb) return ta > tb
            val la = pairLo[a]
            val lb = pairLo[b]
            if (la != lb) return la < lb
            return pairHi[a] < pairHi[b]
        }
    }

    // Reusable open-addressed table mapping sorted literal remainders R to dense entry ids with 4-bit masks.
    // Tracks occupied slot indices per entry so reset clears only previously occupied entries in O(entryCount).
    private class RemainderMaskTable {
        private var tableCapacity: Int = 16
        private var slotToId: IntArray = IntArray(16) { -1 }
        private var entrySlots: IntArray = IntArray(16)
        var entryCount: Int = 0
            private set
        var offsets: IntArray = IntArray(16)
            private set
        var lengths: IntArray = IntArray(16)
            private set
        private var hashes: IntArray = IntArray(16)
        var masks: ByteArray = ByteArray(16)
            private set
        var bothBits: ByteArray = ByteArray(16)
            private set
        var hasNew: BooleanArray = BooleanArray(16)
            private set
        var pool: IntArray = IntArray(64)
            private set
        private var poolSize: Int = 0

        fun reset(expectedEntries: Int, budget: InprocessingBudget): Boolean {
            if (entryCount > 0) {
                if (!budget.visit(entryCount)) return false
                for (id in 0 until entryCount) slotToId[entrySlots[id]] = -1
            }
            val target = maxOf(16, parityHighestPowerOfTwo(maxOf(16, expectedEntries * 2)) * 2)
            if (target > tableCapacity) {
                if (!budget.visit(target)) return false
                tableCapacity = target
                slotToId = IntArray(target) { -1 }
            }
            entryCount = 0
            poolSize = 0
            return true
        }

        fun record(rem: IntArray, len: Int, bits: Int, both: Int, hasNew: Boolean): Int {
            if (entryCount * 2 >= tableCapacity) growTable()
            val h = hashRem(rem, len)
            val mask = tableCapacity - 1
            var slot = h and mask
            while (true) {
                val id = slotToId[slot]
                if (id < 0) {
                    val newId = entryCount++
                    if (newId >= offsets.size) growEntries()
                    if (poolSize + len > pool.size) {
                        pool = pool.copyOf(maxOf(poolSize + len, pool.size * 2))
                    }
                    val start = poolSize
                    for (i in 0 until len) pool[start + i] = rem[i]
                    poolSize += len
                    offsets[newId] = start
                    lengths[newId] = len
                    hashes[newId] = h
                    masks[newId] = bits.toByte()
                    bothBits[newId] = both.toByte()
                    this.hasNew[newId] = hasNew
                    entrySlots[newId] = slot
                    slotToId[slot] = newId
                    return newId
                }
                if (lengths[id] == len && hashes[id] == h && matches(offsets[id], rem, len)) {
                    masks[id] = (masks[id].toInt() or bits).toByte()
                    bothBits[id] = (bothBits[id].toInt() or both).toByte()
                    if (hasNew) this.hasNew[id] = true
                    return id
                }
                slot = (slot + 1) and mask
            }
        }

        private fun matches(start: Int, rem: IntArray, len: Int): Boolean {
            for (i in 0 until len) {
                if (pool[start + i] != rem[i]) return false
            }
            return true
        }

        private fun growEntries() {
            val next = offsets.size * 2
            entrySlots = entrySlots.copyOf(next)
            offsets = offsets.copyOf(next)
            lengths = lengths.copyOf(next)
            hashes = hashes.copyOf(next)
            masks = masks.copyOf(next)
            bothBits = bothBits.copyOf(next)
            hasNew = hasNew.copyOf(next)
        }

        private fun growTable() {
            val newCap = tableCapacity * 2
            val newSlots = IntArray(newCap) { -1 }
            val mask = newCap - 1
            for (id in 0 until entryCount) {
                var slot = hashes[id] and mask
                while (newSlots[slot] >= 0) slot = (slot + 1) and mask
                entrySlots[id] = slot
                newSlots[slot] = id
            }
            tableCapacity = newCap
            slotToId = newSlots
        }

        private fun hashRem(rem: IntArray, len: Int): Int {
            var h = len * -1640531527
            for (i in 0 until len) h = (h * 31) xor (rem[i] * -2048144777)
            return h xor (h ushr 16)
        }
    }
}
