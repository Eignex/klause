package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.siftHeapDown
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

// Compact buffer of active unassigned wide-touching clauses (width 2..maxWidth) using local variable ids
// 0 until activeVarCount; insertion is funded directly from InprocessingBudget so no fixed byte cap drops gates.
internal class ParityClauseBuffer {
    private val varToLocal = MutableIntIntMap(64)
    val localToVar = IntArrayList()
    val lits = IntArrayList()
    val offsets = IntArrayList().apply { add(0) }
    var hasWideClauses: Boolean = false
        private set

    val activeVarCount: Int get() = localToVar.size
    val clauseCount: Int get() = offsets.size - 1

    fun addSortedGlobalClause(
        sortedGlobalLits: IntArray,
        width: Int,
        localScratch: IntArray,
        budget: InprocessingBudget,
    ): Boolean {
        if (!budget.visit(1)) return false
        if (width >= 4) hasWideClauses = true
        for (i in 0 until width) {
            val gLit = sortedGlobalLits[i]
            localScratch[i] = Lit.make(intern(Lit.variable(gLit)), Lit.isPositive(gLit))
        }
        sortByVar(localScratch, width)
        for (i in 0 until width) lits.add(localScratch[i])
        offsets.add(lits.size)
        return true
    }

    private fun intern(globalVar: Int): Int {
        val existing = varToLocal.getOrDefault(globalVar, -1)
        if (existing >= 0) return existing
        val id = localToVar.size
        localToVar.add(globalVar)
        varToLocal.put(globalVar, id)
        return id
    }
}

internal fun sortByVar(lits: IntArray, width: Int) {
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

// Discovers 2-literal conjunction gates g = (l1 && l2) camouflaging XOR clauses (whether un-subsumed,
// partially subsumed, or fully subsumed), folds clauses over those gates via exact 4-bit truth-table masks,
// and records the folded clauses into the parity cube tables. Every folded clause is a sound consequence
// under g := (l1 && l2).
internal class ParityGateFolder(
    private val buffer: ParityClauseBuffer,
    private val tuning: BacktrackTuning,
    private val scratchLimit: Long,
) {
    private val maxWidth = tuning.parityMaxClauseWidth
    private val initialClauseCount = buffer.clauseCount
    private val activeVars = buffer.activeVarCount

    private val workLits = IntArrayList()
    private val workOffsets = IntArrayList()
    private var clauseAlive = BooleanArray(0)
    private var clauseStamp = IntArray(0)
    private var currentStamp = 0

    private val remTable = RemainderMaskTable(maxWidth)
    private val remScratch = IntArray(maxWidth)
    private val subsetScratch = IntArray(maxWidth)
    private val subsetIdxScratch = IntArray(maxWidth)
    private val polarityPosCounts = IntArray(4)
    private val polarityNegCounts = IntArray(4)
    private var subsetWorkSteps = 0

    private var litOccStart = IntArray(0)
    private var litOcc = IntArray(0)
    private val testedPairs = LongHashSet()
    private var priorityCandidates: List<GateCandidate> = emptyList()
    private var priorityCols = IntArray(0)
    var foldedPriority: Boolean = false
        private set
    var hasRemainingWideClauses: Boolean = false
        private set
    var addedRemainingGates: Boolean = false
        private set

    fun foldPriority(
        binaryTernary: ParityCubeTable,
        wide: WideParityCubeTable?,
        rowsBuilder: ExtractedRowsBuilder,
        directPins: IntArrayList,
        zeroGates: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        foldedPriority = false
        hasRemainingWideClauses = false
        if (initialClauseCount < 3 || activeVars < 2) return true
        if (!budget.visit(initialClauseCount)) return false

        litOccStart = IntArray(activeVars * 2 + 1)
        val hasWidthGe3 = BooleanArray(activeVars * 2)
        litOcc = buildInitialOccurrenceIndex(litOccStart, hasWidthGe3)
        val ctx = FoldingContext(binaryTernary, wide, rowsBuilder, directPins, zeroGates, budget)

        val priority = discoverPriorityCandidates(litOccStart, litOcc, hasWidthGe3, testedPairs, budget)
            ?: return false
        priorityCandidates = priority
        if (priority.isNotEmpty()) {
            priorityCols = registerGates(priority, rowsBuilder)
            if (!applyFolding(priority, priorityCols, ctx)) return false
            foldedPriority = true
            hasRemainingWideClauses = hasLiveWideClause()
        } else {
            hasRemainingWideClauses = buffer.hasWideClauses
        }
        return true
    }

    fun foldRemaining(
        binaryTernary: ParityCubeTable,
        wide: WideParityCubeTable?,
        rowsBuilder: ExtractedRowsBuilder,
        directPins: IntArrayList,
        zeroGates: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        addedRemainingGates = false
        if (!hasRemainingWideClauses) return true
        val ctx = FoldingContext(binaryTernary, wide, rowsBuilder, directPins, zeroGates, budget)
        val extra = ArrayList<GateCandidate>()
        if (!discoverRemainingCandidates(litOccStart, litOcc, testedPairs, extra, budget)) return false
        if (extra.isNotEmpty()) {
            val extraCols = registerGates(extra, rowsBuilder)
            if (!foldExtraCandidates(priorityCandidates, priorityCols, extra, extraCols, ctx)) return false
            addedRemainingGates = true
        }
        return true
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

    // Evaluates all untested co-occurring pairs in bounded priority batches ordered by (wideCoCount, totalCoCount)
    // descending, funded directly from the work budget so neither unrelated clauses nor batch size ever drops a gate.
    private fun discoverRemainingCandidates(
        litOccStart: IntArray,
        litOcc: IntArray,
        testedPairs: LongHashSet,
        out: ArrayList<GateCandidate>,
        budget: InprocessingBudget,
    ): Boolean {
        val maxPairs = (scratchLimit / PARITY_PAIR_QUEUE_ENTRY_BYTES)
            .coerceIn(1L, Int.MAX_VALUE.toLong()).toInt()
        val pairs = PairPriorityQueue(maxPairs)
        val wideCounts = IntArray(activeVars)
        val totalCounts = IntArray(activeVars)
        val partners = IntArrayList()
        val touched = IntArrayList()

        for (u in 0 until activeVars) {
            if (!budget.visit(1)) return false
            if (!hasBothPolarities(u, litOccStart)) continue
            if (!collectPartnersForVar(u, litOccStart, litOcc, wideCounts, totalCounts, partners, budget)) {
                return false
            }
            for (i in 0 until partners.size) {
                val v = partners[i]
                val wCount = wideCounts[v]
                val tCount = totalCounts[v]
                wideCounts[v] = 0
                totalCounts[v] = 0
                if (testedPairs.contains((u.toLong() shl 32) or v.toLong())) continue
                if (!budget.visit(1)) return false
                pairs.add(u, v, wCount, tCount)
                if (pairs.size >= maxPairs) {
                    if (!flushPairQueue(pairs, litOccStart, litOcc, touched, out, budget)) return false
                }
            }
            partners.clear()
        }
        if (pairs.size > 0 && !flushPairQueue(pairs, litOccStart, litOcc, touched, out, budget)) return false
        sortCandidates(out)
        return true
    }

    @Suppress("LongParameterList")
    private fun collectPartnersForVar(
        u: Int,
        litOccStart: IntArray,
        litOcc: IntArray,
        wideCounts: IntArray,
        totalCounts: IntArray,
        partners: IntArrayList,
        budget: InprocessingBudget,
    ): Boolean {
        val occStart = litOccStart[u shl 1]
        val occEnd = litOccStart[(u shl 1) + 2]
        for (oi in occStart until occEnd) {
            if ((oi and 3) == 0 && !budget.visit(1)) return false
            val cid = litOcc[oi]
            val cStart = buffer.offsets[cid]
            val cEnd = buffer.offsets[cid + 1]
            val width = cEnd - cStart
            if (width < 2) continue
            val isWide = width >= 4
            for (ci in cStart until cEnd) {
                val v = Lit.variable(buffer.lits[ci])
                if (v <= u || !hasBothPolarities(v, litOccStart)) continue
                if (totalCounts[v] == 0) partners.add(v)
                if (isWide) wideCounts[v]++
                totalCounts[v]++
            }
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun flushPairQueue(
        pairs: PairPriorityQueue,
        litOccStart: IntArray,
        litOcc: IntArray,
        touched: IntArrayList,
        out: ArrayList<GateCandidate>,
        budget: InprocessingBudget,
    ): Boolean {
        if (!pairs.buildHeap(budget)) return false
        while (pairs.heapSize > 0) {
            if (!budget.visit(1)) return false
            val top = pairs.popMax()
            val candidate = evaluateInitialPair(pairs.loAt(top), pairs.hiAt(top), litOccStart, litOcc, touched, budget)
            if (budget.stopped()) return false
            if (candidate != null) out.add(candidate)
        }
        pairs.clear()
        return true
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
        if (touched.size < 3) return null

        if (!remTable.reset(touched.size, budget)) return null
        var anyBothBits = 0
        var anyPosBits = 0
        for (i in 0 until touched.size) {
            if ((i and 3) == 0 && !budget.visit(1)) return null
            val cid = touched[i]
            val start = buffer.offsets[cid]
            val end = buffer.offsets[cid + 1]
            val packed = extractRemainderBits(buffer.lits, start, end, lo, hi, remScratch)
            val remLen = packed ushr 16
            val bits = packed and 0xF
            val both = (packed ushr 4) and 0xF
            anyBothBits = anyBothBits or both
            anyPosBits = anyPosBits or bits
            remTable.record(remScratch, remLen, bits, both)
        }
        if (anyBothBits == 0) return null
        return selectBestPolarity(lo, hi, anyBothBits, anyPosBits, budget)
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

    private fun selectBestPolarity(
        lo: Int,
        hi: Int,
        anyBothBits: Int,
        anyPosBits: Int,
        budget: InprocessingBudget,
    ): GateCandidate? {
        var eligiblePolarities = 0
        for (p in 0..3) {
            val negBit = 1 shl p
            val posBits = 0xF xor negBit
            if ((anyBothBits and negBit) != 0 && (anyPosBits and posBits) == posBits) {
                eligiblePolarities = eligiblePolarities or negBit
            }
        }
        if (eligiblePolarities == 0) return null
        if (!tallyPolarities(eligiblePolarities, budget)) return null
        return pickBestPolarity(lo, hi, eligiblePolarities)
    }

    private fun tallyPolarities(eligiblePolarities: Int, budget: InprocessingBudget): Boolean {
        remTable.buildShorterMasks()
        polarityPosCounts.fill(0)
        polarityNegCounts.fill(0)
        for (id in 0 until remTable.entryCount) {
            if (!chargeSubsetWork(1, budget)) return false
            if (!tallyEntryPolarities(id, eligiblePolarities, budget)) return false
        }
        return true
    }

    private fun tallyEntryPolarities(id: Int, eligiblePolarities: Int, budget: InprocessingBudget): Boolean {
        val raw = remTable.masks[id].toInt() and 0xF
        val both = remTable.bothBits[id].toInt() and 0xF
        val supLen = remTable.lengths[id]
        val shorterOr = if (supLen >= 2) remTable.shorterMaskOr[supLen] else 0
        var needWeakening = 0
        var rem = eligiblePolarities
        while (rem != 0) {
            val p = rem.countTrailingZeroBits()
            val negBit = 1 shl p
            rem = rem xor negBit
            if ((both and negBit) != 0) polarityNegCounts[p]++
            val posBits = 0xF xor negBit
            val rawPos = raw and posBits
            if (rawPos == posBits) {
                polarityPosCounts[p]++
            } else if (rawPos != 0 && supLen >= 2 && ((raw or shorterOr) and posBits) == posBits) {
                needWeakening = needWeakening or negBit
            }
        }
        if (needWeakening == 0) return true
        val eff = weakenMaskForPolarities(id, raw, needWeakening, budget)
        if (eff < 0) return false
        var w = needWeakening
        while (w != 0) {
            val p = w.countTrailingZeroBits()
            val negBit = 1 shl p
            w = w xor negBit
            val posBits = 0xF xor negBit
            if ((eff and posBits) == posBits) polarityPosCounts[p]++
        }
        return true
    }

    private fun pickBestPolarity(lo: Int, hi: Int, eligiblePolarities: Int): GateCandidate? {
        var bestP = -1
        var bestMin = 0
        var bestSum = 0
        for (p in 0..3) {
            if ((eligiblePolarities and (1 shl p)) == 0) continue
            val posCount = polarityPosCounts[p]
            val negCount = polarityNegCounts[p]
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

    private fun effectiveSinglePolarityMask(
        id: Int,
        raw: Int,
        negBit: Int,
        posBits: Int,
        budget: InprocessingBudget,
    ): Int {
        val rawPos = raw and posBits
        if (rawPos == 0 || rawPos == posBits) return raw
        val supLen = remTable.lengths[id]
        if (supLen < 2 || ((raw or remTable.shorterMaskOr[supLen]) and posBits) != posBits) return raw
        return weakenMaskForPolarities(id, raw, negBit, budget)
    }

    // Weakens shorter subset remainders R' into partially covered remainders R (R' subset of R):
    // any clause (R' | X) implies (R | X), recovering partially-subsumed multi-gate clauses.
    // Restricts search to shorter length buckets whose bitmask union can still complete an active
    // polarity, choosing bucket scan or direct subset hash probing by smaller iteration count.
    // Returns -1 if the work budget stops.
    private fun weakenMaskForPolarities(
        id: Int,
        rawMask: Int,
        polarityMask: Int,
        budget: InprocessingBudget,
    ): Int {
        val supLen = remTable.lengths[id]
        val supStart = remTable.offsets[id]
        var mask = rawMask
        var activePolarities = polarityMask
        if (remTable.bucketSize(0) > 0) {
            mask = mask or remTable.lengthMaskOr[0]
            activePolarities = pruneActivePolarities(activePolarities, mask, remTable.maskOrRange(1, supLen))
            if (activePolarities == 0) return mask
        }
        for (subLen in 1 until supLen) {
            val bucketSize = remTable.bucketSize(subLen)
            if (bucketSize == 0) continue
            val needed = neededBitsForPolarities(activePolarities, mask)
            if ((remTable.lengthMaskOr[subLen] and needed) != 0) {
                val subsets = subsetCount(supLen, subLen)
                mask = if (bucketSize <= subsets) {
                    weakenFromBucket(subLen, supStart, supLen, mask, needed, budget)
                } else {
                    weakenFromSubsetProbes(supStart, supLen, subLen, mask, needed, budget)
                }
                if (mask < 0) return -1
            }
            if (subLen + 1 < supLen) {
                val remainingOr = remTable.maskOrRange(subLen + 1, supLen)
                activePolarities = pruneActivePolarities(activePolarities, mask, remainingOr)
                if (activePolarities == 0) return mask
            }
        }
        return mask
    }

    @Suppress("LongParameterList")
    private fun weakenFromBucket(
        subLen: Int,
        supStart: Int,
        supLen: Int,
        initialMask: Int,
        initialNeeded: Int,
        budget: InprocessingBudget,
    ): Int {
        var mask = initialMask
        var needed = initialNeeded
        val bucket = remTable.bucket(subLen)
        val pool = remTable.pool
        val offsets = remTable.offsets
        val masks = remTable.masks
        for (bi in 0 until bucket.size) {
            if (!chargeSubsetWork(1, budget)) return -1
            val sub = bucket[bi]
            val subMask = masks[sub].toInt() and 0xF
            if ((subMask and needed) == 0) continue
            if (isSortedSubset(pool, offsets[sub], subLen, supStart, supLen)) {
                mask = mask or subMask
                needed = needed and mask.inv()
                if (needed == 0) break
            }
        }
        return mask
    }

    @Suppress("LongParameterList")
    private fun weakenFromSubsetProbes(
        supStart: Int,
        supLen: Int,
        subLen: Int,
        initialMask: Int,
        initialNeeded: Int,
        budget: InprocessingBudget,
    ): Int {
        var mask = initialMask
        var needed = initialNeeded
        val pool = remTable.pool
        val subBuf = subsetScratch
        val idx = subsetIdxScratch
        for (k in 0 until subLen) idx[k] = k
        while (true) {
            if (!chargeSubsetWork(PARITY_SUBSET_PROBE_WORK_STEPS, budget)) return -1
            for (k in 0 until subLen) subBuf[k] = pool[supStart + idx[k]]
            val subMask = remTable.findMask(subBuf, subLen)
            if ((subMask and needed) != 0) {
                mask = mask or subMask
                needed = needed and mask.inv()
                if (needed == 0) return mask
            }
            var pos = subLen - 1
            while (pos >= 0 && idx[pos] == supLen - subLen + pos) pos--
            if (pos < 0) return mask
            val next = ++idx[pos]
            for (k in pos + 1 until subLen) idx[k] = next + (k - pos)
        }
    }

    private fun pruneActivePolarities(activePolarities: Int, mask: Int, remainingOr: Int): Int {
        var active = activePolarities
        var rem = activePolarities
        while (rem != 0) {
            val p = rem.countTrailingZeroBits()
            val negBit = 1 shl p
            rem = rem xor negBit
            val posBits = 0xF xor negBit
            if ((mask and posBits) == posBits || ((mask or remainingOr) and posBits) != posBits) {
                active = active xor negBit
            }
        }
        return active
    }

    private fun neededBitsForPolarities(activePolarities: Int, mask: Int): Int {
        var needed = 0
        var rem = activePolarities
        while (rem != 0) {
            val p = rem.countTrailingZeroBits()
            val negBit = 1 shl p
            rem = rem xor negBit
            needed = needed or ((0xF xor negBit) and mask.inv())
        }
        return needed
    }

    private fun subsetCount(supLen: Int, subLen: Int): Int {
        val k = minOf(subLen, supLen - subLen)
        var count = 1
        for (i in 1..k) count = (count * (supLen - k + i)) / i
        return count
    }

    private fun chargeSubsetWork(steps: Int, budget: InprocessingBudget): Boolean {
        subsetWorkSteps += steps
        if (subsetWorkSteps < PARITY_SUBSET_SCAN_STEPS_PER_WORK) return true
        val units = subsetWorkSteps / PARITY_SUBSET_SCAN_STEPS_PER_WORK
        subsetWorkSteps %= PARITY_SUBSET_SCAN_STEPS_PER_WORK
        return budget.visit(units)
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
            maxWidth, varOcc, varToGates, varHasExclusiveGate, globalGateCols,
        )
        // Folding in ascending gate-index order (skipping clauses that already carry a gate >= localGateCol)
        // folds every multi-gate clause once in canonical ascending order without permutation blowup.
        for (gi in 0 until gateCount) {
            foldSingleGate(candidates[gi], localGateCols[gi], globalGateCols[gi], gateExclusive[gi], state, ctx)
            if (ctx.budget.stopped()) return false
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
        localGateCol: Int,
        globalGateCol: Int,
        exclusive: Boolean,
        state: FoldLoopState,
        ctx: FoldingContext,
    ) {
        val occLo = state.varOcc[gate.lo] ?: return
        val occHi = state.varOcc[gate.hi] ?: return
        state.touched.clear()
        val stamp = nextStamp(workOffsets.size - 1)
        collectLiveWorkClauses(occLo, localGateCol, stamp, state.touched)
        collectLiveWorkClauses(occHi, localGateCol, stamp, state.touched)
        if (state.touched.isEmpty()) return

        if (!remTable.reset(state.touched.size, ctx.budget)) return
        state.touchedEntries.clear()
        for (i in 0 until state.touched.size) {
            if (!ctx.budget.visit(1)) return
            val cid = state.touched[i]
            val start = workOffsets[cid]
            val end = workOffsets[cid + 1]
            val packed = extractRemainderBits(workLits, start, end, gate.lo, gate.hi, state.remBuf)
            val remLen = packed ushr 16
            val id = remTable.record(state.remBuf, remLen, packed and 0xF, (packed ushr 4) and 0xF)
            state.touchedEntries.add(id)
        }

        val entryEmitted = BooleanArray(remTable.entryCount)
        emitRemaindersForGate(gate, localGateCol, globalGateCol, entryEmitted, state, ctx)
        if (ctx.budget.stopped()) return
        if (exclusive) {
            for (i in 0 until state.touched.size) {
                val id = state.touchedEntries[i]
                if (id >= 0 && entryEmitted[id]) clauseAlive[state.touched[i]] = false
            }
        }
    }

    @Suppress("LongParameterList")
    private fun emitRemaindersForGate(
        gate: GateCandidate,
        localGateCol: Int,
        globalGateCol: Int,
        entryEmitted: BooleanArray,
        state: FoldLoopState,
        ctx: FoldingContext,
    ) {
        remTable.buildShorterMasks()
        val negBit = 1 shl gate.polarity
        val posBits = 0xF xor negBit
        val posEmitted = BooleanArray(remTable.entryCount)
        for (id in 0 until remTable.entryCount) {
            if (!chargeSubsetWork(1, ctx.budget)) return
            val raw = remTable.masks[id].toInt() and 0xF
            val effPos = effectiveSinglePolarityMask(id, raw, negBit, posBits, ctx.budget)
            if (effPos < 0) return
            val emitPos = (effPos and posBits) == posBits
            val hasNeg = (remTable.bothBits[id].toInt() and negBit) != 0
            if (emitPos) posEmitted[id] = true
            if (!emitPos && !hasNeg) continue
            if (!ctx.budget.visit(1)) return
            val posCovered = (raw and posBits) == 0 || emitPos
            if (posCovered) entryEmitted[id] = true
            val remLen = remTable.lengths[id]
            val remStart = remTable.offsets[id]
            if (emitPos) emitPositiveFold(gate, localGateCol, remStart, remLen, state, ctx)
            if (ctx.budget.stopped()) return
            if (hasNeg) emitNegativeFold(localGateCol, globalGateCol, remStart, remLen, state, ctx)
            if (ctx.budget.stopped()) return
        }
        emitGateUnionRemainders(localGateCol, gate.polarity, posEmitted, state, ctx)
    }

    // Recovers irredundant partially-subsumed multi-gate covers such as (a|c|~z) and (b|d|~z):
    // when two un-emitted remainders R1, R2 jointly cover posBits and differ only on variables of other
    // verified gates, (R1 | A1) && (R2 | A2) soundly implies (R1 | R2 | +g).
    private fun emitGateUnionRemainders(
        localGateCol: Int,
        polarity: Int,
        posEmitted: BooleanArray,
        state: FoldLoopState,
        ctx: FoldingContext,
    ): Boolean {
        var anyFolded = false
        var checked = 0
        val maxRemLen = maxWidth - 1
        val posGateLit = Lit.make(localGateCol, true)
        val prefixes = MutableLongIntMap()
        state.partialCoverIndex.forEachCompatiblePair(
            remTable.masks,
            remTable.entryCount,
            polarity,
            posEmitted,
            groupOf = { id ->
                if (!chargeSubsetWork(PARITY_SUBSET_PROBE_WORK_STEPS, ctx.budget)) return false
                nonGateGroup(id, state.varToGates, prefixes)
            },
        ) { i, j ->
            if ((++checked and 15) == 0 && !ctx.budget.visit(1)) return false
            val unionLen = tryMergeGateRemainders(
                remTable.offsets[i], remTable.lengths[i],
                remTable.offsets[j], remTable.lengths[j],
                state.varToGates, state.unionBuf, maxRemLen,
            )
            if (unionLen <= 0) return@forEachCompatiblePair
            if (tryEmitFoldedClause(state.unionBuf, 0, unionLen, posGateLit, state, ctx)) anyFolded = true
            if (ctx.budget.stopped()) return false
        }
        return anyFolded
    }

    // Only original variables belonging to verified gates can differ. Intern the remaining
    // sorted literal sequence exactly, including polarity and any already folded gate columns.
    private fun nonGateGroup(id: Int, varToGates: Array<IntArrayList?>, prefixes: MutableLongIntMap): Int {
        var prefix = 0
        val start = remTable.offsets[id]
        for (i in start until start + remTable.lengths[id]) {
            val lit = remTable.pool[i]
            val v = Lit.variable(lit)
            if (v < activeVars && varToGates[v] != null) continue
            val key = (prefix.toLong() shl 32) or lit.toLong()
            val found = prefixes.getOrDefault(key, 0)
            if (found != 0) {
                prefix = found
            } else {
                prefix = prefixes.size + 1
                prefixes.put(key, prefix)
            }
        }
        return prefix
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
        val width = remLen + 1
        if (width > maxWidth) return false
        if (!ctx.budget.visit(width)) return false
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
        localGateCol: Int,
        stamp: Int,
        out: IntArrayList,
    ) {
        for (i in 0 until occ.size) {
            val cid = occ[i]
            if (!clauseAlive[cid] || clauseStamp[cid] == stamp) continue
            if (clauseHasGateAtLeast(workLits, workOffsets[cid], workOffsets[cid + 1], localGateCol)) continue
            clauseStamp[cid] = stamp
            out.add(cid)
        }
    }

    private fun clauseHasGateAtLeast(lits: IntArrayList, start: Int, end: Int, minGateCol: Int): Boolean {
        for (i in start until end) {
            if (Lit.variable(lits[i]) >= minGateCol) return true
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
        val varOcc: Array<IntArrayList?>,
        val varToGates: Array<IntArrayList?>,
        val varHasExclusiveGate: BooleanArray,
        val globalGateCols: IntArray,
    ) {
        val touched = IntArrayList()
        val touchedEntries = IntArrayList()
        val partialCoverIndex = PartialCoverIndex()
        val remBuf = IntArray(maxWidth)
        val unionBuf = IntArray(maxWidth)
        val emitLocal = IntArray(maxWidth)
        val emitGlobal = IntArray(maxWidth)
        val colsScratch = IntArray(maxWidth)
    }

    // Bounded primitive max-heap ordering a batch of unique variable pairs by (wideCoCount, totalCoCount)
    // descending, tie-breaking deterministically by (lo, hi) ascending.
    private class PairPriorityQueue(private val maxPairs: Int) {
        private var capacity = minOf(maxPairs, 64)
        private var pairLo = IntArray(capacity)
        private var pairHi = IntArray(capacity)
        private var pairWide = IntArray(capacity)
        private var pairTotal = IntArray(capacity)
        private var heap = IntArray(capacity)
        var size: Int = 0
            private set
        var heapSize: Int = 0
            private set

        fun loAt(index: Int): Int = pairLo[index]

        fun hiAt(index: Int): Int = pairHi[index]

        fun add(lo: Int, hi: Int, wideCount: Int, totalCount: Int) {
            if (size >= capacity) grow()
            val idx = size++
            pairLo[idx] = lo
            pairHi[idx] = hi
            pairWide[idx] = wideCount
            pairTotal[idx] = totalCount
        }

        fun clear() {
            size = 0
            heapSize = 0
        }

        fun buildHeap(budget: InprocessingBudget): Boolean {
            heapSize = size
            for (i in 0 until heapSize) heap[i] = i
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

        private fun grow() {
            val next = minOf(maxPairs, maxOf(size + 1, capacity * 2))
            pairLo = pairLo.copyOf(next)
            pairHi = pairHi.copyOf(next)
            pairWide = pairWide.copyOf(next)
            pairTotal = pairTotal.copyOf(next)
            heap = IntArray(next)
            capacity = next
        }

        private fun siftDown(start: Int) = siftHeapDown(
            start, heapSize,
            precedes = { a, b -> higherPriority(heap[a], heap[b]) },
            swap = { a, b -> heap[a] = heap[b].also { heap[b] = heap[a] } },
        )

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
    // Tracks occupied slot indices per entry so reset clears only previously occupied entries in O(entryCount),
    // and buckets entries by length so subset weakening checks only plausible shorter remainders.
    private class RemainderMaskTable(private val maxRemLen: Int) {
        private var tableCapacity: Int = 16
        private var slotToId: IntArray = IntArray(16) { -1 }
        private var entrySlots: IntArray = IntArray(16)
        private val idsByLength: Array<IntArrayList> = Array(maxRemLen) { IntArrayList() }
        val lengthMaskOr: IntArray = IntArray(maxRemLen)
        val shorterMaskOr: IntArray = IntArray(maxRemLen)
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
        var pool: IntArray = IntArray(64)
            private set
        private var poolSize: Int = 0

        fun bucket(len: Int): IntArrayList = idsByLength[len]

        fun bucketSize(len: Int): Int = idsByLength[len].size

        fun buildShorterMasks() {
            var acc = 0
            for (len in 0 until maxRemLen) {
                shorterMaskOr[len] = acc
                acc = acc or lengthMaskOr[len]
            }
        }

        fun maskOrRange(fromLen: Int, toLenExclusive: Int): Int {
            var acc = 0
            for (len in fromLen until toLenExclusive) acc = acc or lengthMaskOr[len]
            return acc
        }

        fun reset(expectedEntries: Int, budget: InprocessingBudget): Boolean {
            if (entryCount > 0) {
                if (!budget.visit((entryCount + 3) ushr 2)) return false
                for (id in 0 until entryCount) slotToId[entrySlots[id]] = -1
                for (len in 0 until maxRemLen) {
                    idsByLength[len].clear()
                    lengthMaskOr[len] = 0
                }
            }
            val target = maxOf(16, parityHighestPowerOfTwo(maxOf(16, expectedEntries * 2)) * 2)
            if (target > tableCapacity) {
                if (!budget.visit((target + 3) ushr 2)) return false
                tableCapacity = target
                slotToId = IntArray(target) { -1 }
            }
            entryCount = 0
            poolSize = 0
            return true
        }

        fun record(rem: IntArray, len: Int, bits: Int, both: Int): Int {
            if (entryCount * 2 >= tableCapacity) growTable()
            lengthMaskOr[len] = lengthMaskOr[len] or bits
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
                    entrySlots[newId] = slot
                    slotToId[slot] = newId
                    idsByLength[len].add(newId)
                    return newId
                }
                if (lengths[id] == len && hashes[id] == h && matches(offsets[id], rem, len)) {
                    masks[id] = (masks[id].toInt() or bits).toByte()
                    bothBits[id] = (bothBits[id].toInt() or both).toByte()
                    return id
                }
                slot = (slot + 1) and mask
            }
        }

        fun findMask(rem: IntArray, len: Int): Int {
            val h = hashRem(rem, len)
            val mask = tableCapacity - 1
            var slot = h and mask
            while (true) {
                val id = slotToId[slot]
                if (id < 0) return 0
                if (lengths[id] == len && hashes[id] == h && matches(offsets[id], rem, len)) {
                    return masks[id].toInt() and 0xF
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

// Drops the polarity's negative truth-table bit so a 4-bit mask projects onto the 3 positive bits (0..7).
internal fun compactPosMask(rawMask: Int, lowMask: Int, highMask: Int): Int =
    (rawMask and lowMask) or ((rawMask ushr 1) and highMask)

// Build each mask bucket backwards so its head at i lists exactly the compatible j > i.
// Following those saved heads forwards preserves lexicographic emission across interleaved groups.
internal class PartialCoverIndex {
    private val partialIds = IntArrayList()
    private val first = IntArrayList()
    private val partner = IntArrayList()
    private val next = IntArrayList()

    private fun collectPartials(
        masks: ByteArray,
        entryCount: Int,
        posEmitted: BooleanArray,
        lowMask: Int,
        highMask: Int,
    ): Int {
        partialIds.clear()
        var covered = 0
        var hasTwoBits = false
        var needed = 0
        for (id in 0 until entryCount) {
            if (posEmitted[id]) continue
            val compact = compactPosMask(masks[id].toInt(), lowMask, highMask)
            if (compact == 0 || compact == 7) continue
            partialIds.add(id)
            covered = covered or compact
            if (compact.countOneBits() == 2) hasTwoBits = true
            needed = needed or (1 shl (7 xor compact))
        }
        // Two proper subsets can cover three bits only if one supplies two of them.
        return if (covered == 7 && hasTwoBits) needed else 0
    }

    inline fun forEachCompatiblePair(
        masks: ByteArray,
        entryCount: Int,
        polarity: Int,
        posEmitted: BooleanArray,
        groupOf: (Int) -> Int,
        onPair: (Int, Int) -> Unit,
    ) {
        val lowMask = (1 shl polarity) - 1
        val highMask = 7 xor lowMask
        val needed = collectPartials(masks, entryCount, posEmitted, lowMask, highMask)
        if (needed == 0) return

        val heads = MutableLongIntMap()
        first.clear()
        partner.clear()
        next.clear()
        for (a in partialIds.size - 1 downTo 0) {
            val id = partialIds[a]
            val compact = compactPosMask(masks[id].toInt(), lowMask, highMask)
            val group = groupOf(id).toLong() shl 3
            first.add(heads.getOrDefault(group or (7 xor compact).toLong(), -1))
            var subset = compact
            while (subset != 0) {
                if (needed and (1 shl subset) != 0) {
                    val key = group or subset.toLong()
                    next.add(heads.getOrDefault(key, -1))
                    heads.put(key, partner.size)
                    partner.add(id)
                }
                subset = (subset - 1) and compact
            }
        }
        for (a in 0 until partialIds.size) {
            val i = partialIds[a]
            var link = first[partialIds.size - 1 - a]
            while (link >= 0) {
                onPair(i, partner[link])
                link = next[link]
            }
        }
    }
}
