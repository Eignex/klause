package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Native-lane storage for learned pseudo-Boolean rows `Σ weights(k)·literals(k) ≥ degree`.
// Compact word-width rows propagate via trailed slack over static per-literal postings and descending weights;
// wide rows fall back to exact sums. Logical retirement clears payloads and compacts postings lazily on touch.
internal class NativePbRows(private val state: PropagationState) : Trailed {

    private class Row(
        var literals: IntArray,
        var compactWeights: LongArray?,
        var exactWeights: Array<BigInt>?,
        val compactLimit: Long,
        val compactDegree: Long,
        val compactMaxWeight: Long,
        val exactLimit: BigInt?,
        val exactDegree: BigInt?,
        val lbd: Int,
        val permanent: Boolean,
        val origin: Int,
        val admissionKey: Long,
        var slack: Long,
        var prefix: Int,
        var baseTrailPos: Int,
    ) {
        var tier: ClauseTier = ClauseTier.UNSET
        var used: Boolean = false
        var consumed: Boolean = false
        var retired: Boolean = false
        var reasonRefCount: Int = 0
        var inPendingCheck: Boolean = false
        val isCompact: Boolean get() = compactWeights != null
        val size: Int get() = literals.size
    }

    private val boolTruth = checkNotNull(state.assignments.nativeTruth)
    private val reasons = state.booleanReasons
    private val rows = ArrayList<Row>()
    private val literalCount = state.problem.numBoolVars * 2
    private val watches: Array<LongArrayList?> = arrayOfNulls(literalCount)
    private val watchHasRetired = BooleanArray(literalCount)

    // Rows admitted above level 0 whose `baseTrailPos` exceeds 0 and may need a slack resync on retraction.
    private val unsyncedBaseRows = IntArrayList()

    // Rows needing an immediate check on the next `propagate()` (e.g. after retraction resync or exact-row check).
    private val pendingChecks = IntArrayList()

    // Reversible trail for compact row `slack` and `prefix` updates, batched per propagation step.
    // Tag 0 = slack, tag 1 = prefix (encoded in the sign/bit of undoRowId).
    private val undoRowId = IntArrayList()
    private val undoOldValue = LongArrayList()
    private val undoFrameStart = IntArrayList()

    private var retiredCount = 0
    private var activePostings = 0L
    private var bindingFloor = -1
    private var lastConflictExcess = 0L

    val count: Int get() = rows.size
    val activeCount: Int get() = rows.size - retiredCount
    val activePostingCount: Long get() = activePostings

    fun overCap(cap: Int): Boolean =
        activePostings > cap.toLong().coerceAtLeast(1L) * PB_POSTING_CAP_PER_CLAUSE || activeCount > cap

    fun addRow(
        weights: LongArray,
        literals: IntArray,
        degree: Long,
        lbd: Int,
        permanent: Boolean,
        origin: Int,
        bcpHead: Int,
    ): Int {
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Constructed)
        val n = literals.size
        val sortedLits: IntArray
        val sortedWeights: LongArray
        var total = 0L
        var minW = Long.MAX_VALUE
        var descending = true
        for (i in 0 until n) {
            val w = weights[i]
            total += w
            if (w < minW) minW = w
            if (i > 0 && w > weights[i - 1]) descending = false
        }
        if (descending) {
            sortedLits = literals.copyOf()
            sortedWeights = weights.copyOf()
        } else {
            // Partition terms heavier than `minW` ahead of the tail so mostly-uniform rows avoid O(n log n) sorting.
            var heavyCount = 0
            for (i in 0 until n) if (weights[i] > minW) heavyCount++
            if (heavyCount * PB_HEAVY_SORT_RATIO <= n) {
                sortedLits = IntArray(n)
                sortedWeights = LongArray(n)
                val heavyIdx = IntArray(heavyCount)
                var h = 0
                var tail = heavyCount
                for (i in 0 until n) {
                    if (weights[i] > minW) {
                        heavyIdx[h++] = i
                    } else {
                        sortedLits[tail] = literals[i]
                        sortedWeights[tail] = weights[i]
                        tail++
                    }
                }
                if (heavyCount > 1) {
                    val order = argsortBy(heavyCount) { a, b -> weights[heavyIdx[b]].compareTo(weights[heavyIdx[a]]) }
                    for (i in 0 until heavyCount) {
                        val src = heavyIdx[order[i]]
                        sortedLits[i] = literals[src]
                        sortedWeights[i] = weights[src]
                    }
                } else if (heavyCount == 1) {
                    val src = heavyIdx[0]
                    sortedLits[0] = literals[src]
                    sortedWeights[0] = weights[src]
                }
            } else {
                val order = argsortBy(n) { a, b -> weights[b].compareTo(weights[a]) }
                sortedLits = IntArray(n) { literals[order[it]] }
                sortedWeights = LongArray(n) { weights[order[it]] }
            }
        }
        val limit = total - degree
        val maxWeight = if (n > 0) sortedWeights[0] else 0L
        val rowId = rows.size
        val initialSlack = computeCompactSlack(sortedLits, sortedWeights, limit, bcpHead)
        val basePos = if (state.levelToDecisionVar.size == 0) 0 else bcpHead
        val row = Row(
            literals = sortedLits,
            compactWeights = sortedWeights,
            exactWeights = null,
            compactLimit = limit,
            compactDegree = degree,
            compactMaxWeight = maxWeight,
            exactLimit = null,
            exactDegree = null,
            lbd = lbd,
            permanent = permanent,
            origin = origin,
            admissionKey = state.nextLearnedAdmissionKey++,
            slack = initialSlack,
            prefix = 0,
            baseTrailPos = basePos,
        )
        return registerRow(rowId, row, bcpHead)
    }

    fun addRow(
        weights: Array<BigInt>,
        literals: IntArray,
        degree: BigInt,
        lbd: Int,
        permanent: Boolean,
        origin: Int,
        bcpHead: Int,
    ): Int {
        var total = BIG_ZERO
        var largest = BIG_ZERO
        for (w in weights) {
            state.checkFiniteWork()
            state.checkIntegerScalarWork(total, w)
            total += w
            if (w > largest) largest = w
        }
        state.checkIntegerScalarWork(degree, largest)
        if (total.fitsLong() && (degree + largest).fitsLong()) {
            return addRow(
                LongArray(weights.size) { weights[it].toLongExact() },
                literals,
                degree.toLongExact(),
                lbd,
                permanent,
                origin,
                bcpHead,
            )
        }
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Constructed)
        val n = literals.size
        val order = argsortBy(n) { a, b -> weights[b].compareTo(weights[a]) }
        val sortedLits = IntArray(n) { literals[order[it]] }
        val sortedWeights = Array(n) { weights[order[it]] }
        val limit = total - degree
        val rowId = rows.size
        val basePos = if (state.levelToDecisionVar.size == 0) 0 else bcpHead
        val row = Row(
            literals = sortedLits,
            compactWeights = null,
            exactWeights = sortedWeights,
            compactLimit = 0L,
            compactDegree = 0L,
            compactMaxWeight = 0L,
            exactLimit = limit,
            exactDegree = degree,
            lbd = lbd,
            permanent = permanent,
            origin = origin,
            admissionKey = state.nextLearnedAdmissionKey++,
            slack = 0L,
            prefix = 0,
            baseTrailPos = basePos,
        )
        return registerRow(rowId, row, bcpHead)
    }

    private fun registerRow(rowId: Int, row: Row, bcpHead: Int): Int {
        state.checkBindingCurrent()
        rows.add(row)
        state.admittedPbRows++
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Admitted)
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Asserted)
        val lits = row.literals
        state.work += lits.size.toLong() * 2L + 4L
        for (k in lits.indices) {
            val lit = lits[k]
            val list = watches[lit] ?: LongArrayList(4).also { watches[lit] = it }
            list.add(packPosting(rowId, k))
        }
        activePostings += lits.size.toLong()
        if (row.baseTrailPos > 0) unsyncedBaseRows.add(rowId)
        if (bcpHead == state.boolPinOrder.size) {
            if (!checkRowImmediate(rowId, row, ExecutionControl.Never)) {
                return -1 - rowId
            }
        } else {
            enqueuePendingCheck(rowId, row)
        }
        return rowId
    }

    private fun computeCompactSlack(literals: IntArray, weights: LongArray, limit: Long, bcpHead: Int): Long {
        val allPropagated = bcpHead >= state.boolPinOrder.size
        var slack = limit
        for (k in literals.indices) {
            state.work++
            val lit = literals[k]
            val v = Lit.variable(lit)
            if (boolTruth[v].toInt() == 1 + (lit and 1)) {
                if (allPropagated || pinIndexBefore(v, bcpHead)) slack -= weights[k]
            }
        }
        return slack
    }

    // When bcpHead < trail.size, only pins strictly below bcpHead have already fired propagateFalse.
    private fun pinIndexBefore(v: Int, bcpHead: Int): Boolean {
        val trail = state.boolPinOrder
        for (i in bcpHead until trail.size) {
            if (trail[i] == v) return false
        }
        return true
    }

    private fun enqueuePendingCheck(rowId: Int, row: Row) {
        if (!row.inPendingCheck && !row.retired) {
            row.inPendingCheck = true
            pendingChecks.add(rowId)
        }
    }

    fun checkPending(cancellation: ExecutionControl): Boolean {
        if (pendingChecks.size == 0) return true
        var i = 0
        while (i < pendingChecks.size) {
            val rowId = pendingChecks[i++]
            val row = rows[rowId]
            row.inPendingCheck = false
            if (row.retired) continue
            if (!checkRowImmediate(rowId, row, cancellation)) {
                // Keep remaining pending checks for after undo, though undo clears or re-queues as needed.
                pendingChecks.clear()
                return false
            }
        }
        pendingChecks.clear()
        return true
    }

    private fun checkRowImmediate(rowId: Int, row: Row, cancellation: ExecutionControl): Boolean {
        if (row.isCompact) {
            val slack = row.slack
            if (slack < 0L) return recordConflict(rowId, row, -slack - 1L)
            if (row.size > 0 && row.compactMaxWeight > slack) {
                val startUndo = undoRowId.size
                return try {
                    pinCompactHeavierThan(rowId, row, slack, cancellation)
                } finally {
                    commitUndoFrame(startUndo)
                }
            }
            return true
        }
        return propagateExactRow(rowId, row, cancellation)
    }

    // Called once per falsified literal popped by NativeSatState BCP.
    fun propagateFalse(falseLit: Int, truthPage: ByteArray?, cancellation: ExecutionControl): Boolean {
        val list = watches[falseLit] ?: return true
        if (watchHasRetired[falseLit]) dropRetiredPostings(falseLit, list)
        val size = list.size
        if (size == 0) return true
        val startUndo = undoRowId.size
        var work = 0L
        var i = 0
        return try {
            while (i < size) {
                val posting = list[i++]
                val rowId = posting.toInt()
                val row = rows[rowId]
                work++
                if (row.retired) continue
                if (row.isCompact) {
                    val termIdx = (posting ushr 32).toInt()
                    val weights = checkNotNull(row.compactWeights)
                    val oldSlack = row.slack
                    val newSlack = oldSlack - weights[termIdx]
                    logSlack(rowId, oldSlack)
                    row.slack = newSlack
                    if (newSlack < 0L) {
                        state.work += work
                        work = 0L
                        return recordConflict(rowId, row, -newSlack - 1L)
                    }
                    val prefix = row.prefix
                    if (prefix < weights.size && weights[prefix] > newSlack) {
                        state.work += work
                        work = 0L
                        if (!pinCompactHeavierThan(rowId, row, newSlack, cancellation)) return false
                    }
                } else {
                    state.work += work
                    work = 0L
                    if (!propagateExactRow(rowId, row, cancellation)) return false
                }
            }
            state.work += work
            true
        } finally {
            commitUndoFrame(startUndo)
        }
    }

    private fun pinCompactHeavierThan(
        rowId: Int,
        row: Row,
        slack: Long,
        cancellation: ExecutionControl,
    ): Boolean {
        val lits = row.literals
        val weights = checkNotNull(row.compactWeights)
        val oldPrefix = row.prefix
        var next = oldPrefix
        var visited = 0
        while (next < weights.size) {
            val w = weights[next]
            if (w <= slack) break
            if (stopRequested(cancellation, visited++)) {
                if (next != oldPrefix) {
                    logPrefix(rowId, oldPrefix)
                    row.prefix = next
                }
                state.runCancelled = true
                return false
            }
            state.work++
            val lit = lits[next]
            val v = Lit.variable(lit)
            if (boolTruth[v].toInt() == 0) {
                pinFromRow(rowId, next, lit, w - slack - 1L)
            }
            next++
        }
        if (next != oldPrefix) {
            logPrefix(rowId, oldPrefix)
            row.prefix = next
        }
        return true
    }

    private fun propagateExactRow(rowId: Int, row: Row, cancellation: ExecutionControl): Boolean {
        val lits = row.literals
        val weights = checkNotNull(row.exactWeights)
        val limit = checkNotNull(row.exactLimit)
        var falseWeight = BIG_ZERO
        for (k in lits.indices) {
            if (stopRequested(cancellation, k)) {
                state.runCancelled = true
                return false
            }
            state.work++
            val lit = lits[k]
            if (boolTruth[Lit.variable(lit)].toInt() == 1 + (lit and 1)) {
                falseWeight += weights[k]
            }
        }
        val slack = limit - falseWeight
        if (slack < BIG_ZERO) return recordConflict(rowId, row, cutoffExcess(-slack - BIG_ONE))
        for (k in lits.indices) {
            val w = weights[k]
            if (w <= slack) break
            if (stopRequested(cancellation, k)) {
                state.runCancelled = true
                return false
            }
            state.work++
            val lit = lits[k]
            val v = Lit.variable(lit)
            if (boolTruth[v].toInt() == 0) {
                pinFromRow(rowId, k, lit, cutoffExcess(w - slack - BIG_ONE))
            }
        }
        return true
    }

    private fun pinFromRow(rowId: Int, termIdx: Int, lit: Int, excess: Long) {
        val level = state.levelToDecisionVar.size
        markUsed(rowId)
        state.currentFactor = if (level == 0) -1 else NATIVE_PB_FACTOR_BASE - rowId
        state.currentLevel = level
        val stores = reasons.storesAntecedents
        val reason = if (level == 0 || !stores) null else state.nativePbReason(rowId, termIdx, excess)
        check(state.pinBool(Lit.variable(lit), Lit.isPositive(lit), reason))
    }

    private fun recordConflict(rowId: Int, row: Row, excess: Long): Boolean {
        markUsed(rowId)
        lastConflictExcess = excess
        state.nativeConflictPbRow = rowId
        state.nativeCutoffConflict = false
        state.nativeConflictReason = null
        val currentLevel = state.levelToDecisionVar.size
        val levels = IntHashSet()
        val lits = row.literals
        for (k in lits.indices) {
            state.work++
            val lit = lits[k]
            val v = Lit.variable(lit)
            if (boolTruth[v].toInt() == 1 + (lit and 1)) {
                val lvl = reasons.levelAt(v)
                if (lvl > 0) levels.add(lvl)
            }
        }
        state.conflictLevels = levels.toIntArray()
        return false
    }

    fun conflictLevelOf(rowId: Int): Int {
        val row = rows[rowId]
        var max = 0
        for (lit in row.literals) {
            val v = Lit.variable(lit)
            if (boolTruth[v].toInt() == 1 + (lit and 1)) {
                val lvl = reasons.levelAt(v)
                if (lvl > max) max = lvl
            }
        }
        return max
    }

    // Lazily builds the clausal fallback reason when PB resolution declines or is disabled.
    fun conflictClause(rowId: Int): IntArray {
        val currentLevel = state.levelToDecisionVar.size
        return explain(rowId, -1, lastConflictExcess, -1, currentLevel)
    }

    fun explain(rowId: Int, excludedTerm: Int, excess: Long, atTrail: Int, atLevel: Int): IntArray {
        val row = rows[rowId]
        val lits = row.literals
        val out = IntArrayList()
        var remaining = excess
        val compactWeights = row.compactWeights
        val exactWeights = row.exactWeights
        for (i in lits.size - 1 downTo 0) {
            state.work++
            if (i == excludedTerm) continue
            val lit = lits[i]
            val v = Lit.variable(lit)
            if (boolTruth[v].toInt() != 1 + (lit and 1)) continue
            val level = reasons.levelAt(v)
            if (level <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
            if (level < atLevel && remaining > 0L) {
                val w = if (compactWeights != null) {
                    compactWeights[i]
                } else {
                    val ew = checkNotNull(exactWeights)[i]
                    if (ew.fitsLong()) ew.toLongExact() else -1L
                }
                if (w in 0L..remaining) {
                    remaining -= w
                    continue
                }
            }
            out.add(lit)
        }
        return out.toIntArray()
    }

    fun loadArithmeticReason(rowId: Int, target: PbAccumulator, budget: ArithmeticLearningBudget): Boolean {
        if (rowId !in 0 until rows.size) return false
        val row = rows[rowId]
        if (row.retired) return false
        markUsed(rowId)
        val compact = row.compactWeights
        if (compact != null) {
            return target.loadPb(compact, row.literals, row.compactDegree)
        }
        budget.spend(work = row.literals.size.toLong(), bytes = row.literals.size.toLong() * 8L)
        return target.loadPb(checkNotNull(row.exactWeights), row.literals, checkNotNull(row.exactDegree))
    }

    fun markUsed(rowId: Int) {
        if (rowId !in 0 until rows.size) return
        val row = rows[rowId]
        if (row.retired) return
        if (!row.consumed) {
            row.consumed = true
            state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Consumed)
        }
        row.used = true
    }

    fun noteBoolReason(rowId: Int, delta: Int) {
        if (rowId !in 0 until rows.size) return
        val row = rows[rowId]
        val next = row.reasonRefCount + delta
        check(next >= 0)
        row.reasonRefCount = next
    }

    fun recheckAfterUndo(rowId: Int) {
        if (rowId !in 0 until rows.size) return
        enqueuePendingCheck(rowId, rows[rowId])
    }

    fun onRetraction(newTrailSize: Int, newLevel: Int) {
        if (pendingChecks.size > 0) {
            for (i in 0 until pendingChecks.size) {
                val id = pendingChecks[i]
                if (id in 0 until rows.size) rows[id].inPendingCheck = false
            }
            pendingChecks.clear()
        }
        var kept = 0
        for (i in 0 until unsyncedBaseRows.size) {
            val rowId = unsyncedBaseRows[i]
            val row = rows[rowId]
            if (row.retired) continue
            if (row.baseTrailPos > newTrailSize) {
                if (row.isCompact) {
                    val newSlack = computeCompactSlack(row.literals, checkNotNull(row.compactWeights), row.compactLimit,
                        newTrailSize)
                    row.slack = newSlack
                    row.prefix = 0
                    if (newSlack < row.compactMaxWeight) enqueuePendingCheck(rowId, row)
                } else {
                    enqueuePendingCheck(rowId, row)
                }
                row.baseTrailPos = if (newLevel == 0) 0 else newTrailSize
            }
            if (row.baseTrailPos > 0) unsyncedBaseRows[kept++] = rowId
        }
        unsyncedBaseRows.truncateTo(kept)
    }

    fun beginBindingScope() {
        check(bindingFloor < 0)
        bindingFloor = rows.size
    }

    fun endBindingScope() {
        val floor = bindingFloor
        if (floor < 0) return
        bindingFloor = -1
        for (rowId in rows.size - 1 downTo floor) {
            state.work++
            val row = rows[rowId]
            if (!row.retired && !row.permanent && row.origin == OWN_ORIGIN) {
                check(row.reasonRefCount == 0)
                retireRow(row)
            }
        }
    }

    // Reduces non-permanent PB rows at any decision level (logical retirement protects every row serving as a trail
    // reason without renumbering handles; slot compaction runs at level 0). When triggered by the watch-posting cap,
    // reduces to half the cap so reduction is amortized across subsequent admissions.
    fun reduce(
        cap: Int,
        tiered: Boolean,
        glueThreshold: Int,
        midThreshold: Int,
        retiredPerMille: Int,
    ): Int {
        if (activeCount == 0) return 0
        val postingCap = cap.toLong().coerceAtLeast(1L) * PB_POSTING_CAP_PER_CLAUSE
        val overPosting = activePostings > postingCap || activeCount > cap
        if (!overPosting && retiredPerMille == 0) {
            if (retiredCount > 0 && retiredCount * 2 >= rows.size) compactAtRoot()
            return 0
        }
        val targetPostings = if (overPosting) (postingCap / PB_POSTING_REDUCE_DIVISOR).coerceAtLeast(1L) else postingCap
        val targetCount = if (overPosting) (cap / 2).coerceAtLeast(1) else cap
        val idleCandidates = IntArrayList()
        val overflowCandidates = IntArrayList()
        val coreCandidates = IntArrayList()
        for (rowId in rows.indices) {
            state.work++
            val row = rows[rowId]
            if (row.retired || row.permanent || row.reasonRefCount > 0) continue
            val lbd = row.lbd
            val used = row.used
            if (tiered) {
                val tier = row.tier.takeUnless { it == ClauseTier.UNSET } ?: when {
                    lbd <= glueThreshold -> ClauseTier.CORE
                    lbd <= midThreshold -> ClauseTier.MID
                    else -> ClauseTier.LOCAL
                }
                val next = when (tier) {
                    ClauseTier.CORE -> ClauseTier.CORE
                    ClauseTier.MID -> if (used) ClauseTier.MID else ClauseTier.LOCAL
                    ClauseTier.LOCAL -> if (used) ClauseTier.MID else ClauseTier.LOCAL
                    ClauseTier.UNSET -> error("tier was resolved")
                }
                row.tier = next
                row.used = false
                when {
                    tier == ClauseTier.LOCAL && !used -> idleCandidates.add(rowId)
                    tier != ClauseTier.CORE -> overflowCandidates.add(rowId)
                    else -> coreCandidates.add(rowId)
                }
            } else {
                row.used = false
                when {
                    lbd > glueThreshold && !used -> idleCandidates.add(rowId)
                    lbd > glueThreshold -> overflowCandidates.add(rowId)
                    else -> coreCandidates.add(rowId)
                }
            }
        }
        var retired = 0
        if (idleCandidates.size > 0 && (retiredPerMille > 0 || overPosting)) {
            sortWorstFirst(idleCandidates)
            val targetDrop = if (retiredPerMille > 0) {
                ((idleCandidates.size.toLong() * retiredPerMille + 999L) / 1000L).toInt()
            } else 0
            for (i in 0 until idleCandidates.size) {
                if (i >= targetDrop && activePostings <= targetPostings && activeCount <= targetCount) break
                val row = rows[idleCandidates[i]]
                retireRow(row)
                retired++
            }
        }
        if ((activePostings > targetPostings || activeCount > targetCount) && overflowCandidates.size > 0) {
            sortWorstFirst(overflowCandidates)
            for (i in 0 until overflowCandidates.size) {
                if (activePostings <= targetPostings && activeCount <= targetCount) break
                val row = rows[overflowCandidates[i]]
                retireRow(row)
                retired++
            }
        }
        if ((activePostings > targetPostings || activeCount > targetCount) && coreCandidates.size > 0) {
            sortWorstFirst(coreCandidates)
            for (i in 0 until coreCandidates.size) {
                if (activePostings <= targetPostings && activeCount <= targetCount) break
                val row = rows[coreCandidates[i]]
                retireRow(row)
                retired++
            }
        }
        if (retiredCount > 0 && retiredCount * 2 >= rows.size) compactAtRoot()
        return retired
    }

    private fun sortWorstFirst(ids: IntArrayList) {
        val n = ids.size
        if (n <= 1) return
        val order = argsortBy(n) { a, b ->
            val ra = rows[ids[a]]
            val rb = rows[ids[b]]
            val lbdCmp = rb.lbd.compareTo(ra.lbd)
            if (lbdCmp != 0) lbdCmp else {
                val sizeCmp = rb.size.compareTo(ra.size)
                if (sizeCmp != 0) sizeCmp else ra.admissionKey.compareTo(rb.admissionKey)
            }
        }
        val sorted = IntArray(n) { ids[order[it]] }
        for (i in 0 until n) ids[i] = sorted[i]
    }

    private fun retireRow(row: Row) {
        if (row.retired) return
        row.retired = true
        retiredCount++
        val lits = row.literals
        activePostings -= lits.size.toLong()
        for (lit in lits) watchHasRetired[lit] = true
        row.literals = emptyIntArray()
        row.compactWeights = null
        row.exactWeights = null
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Retired)
    }

    private fun dropRetiredPostings(lit: Int, list: LongArrayList) {
        var write = 0
        for (read in 0 until list.size) {
            state.work++
            val entry = list[read]
            if (rows[entry.toInt()].retired) continue
            if (write != read) list[write] = entry
            write++
        }
        list.truncateTo(write)
        watchHasRetired[lit] = false
    }

    // Compacts retired row slots at level 0 when no trail reason references any PB row.
    private fun compactAtRoot() {
        if (state.levelToDecisionVar.size != 0 || bindingFloor >= 0) return
        for (i in rows.indices) if (!rows[i].retired && rows[i].reasonRefCount > 0) return
        val remap = IntArray(rows.size) { -1 }
        var survivors = 0
        for (i in rows.indices) {
            state.work++
            if (!rows[i].retired) remap[i] = survivors++
        }
        if (survivors == rows.size) return
        for (lit in watches.indices) {
            val list = watches[lit] ?: continue
            var write = 0
            for (read in 0 until list.size) {
                state.work++
                val entry = list[read]
                val nextId = remap[entry.toInt()]
                if (nextId < 0) continue
                list[write++] = packPosting(nextId, (entry ushr 32).toInt())
            }
            list.truncateTo(write)
            watchHasRetired[lit] = false
            if (write == 0) watches[lit] = null
        }
        for (i in 0 until undoRowId.size) {
            val encoded = undoRowId[i]
            if (encoded == RETIRED_UNDO) continue
            val oldId = if (encoded >= 0) encoded else encoded.inv()
            val nextId = remap[oldId]
            undoRowId[i] = when {
                nextId < 0 -> RETIRED_UNDO
                encoded >= 0 -> nextId
                else -> nextId.inv()
            }
        }
        var keptUnsynced = 0
        for (i in 0 until unsyncedBaseRows.size) {
            val nextId = remap[unsyncedBaseRows[i]]
            if (nextId >= 0) unsyncedBaseRows[keptUnsynced++] = nextId
        }
        unsyncedBaseRows.truncateTo(keptUnsynced)
        var keptPending = 0
        for (i in 0 until pendingChecks.size) {
            val nextId = remap[pendingChecks[i]]
            if (nextId >= 0) pendingChecks[keptPending++] = nextId
        }
        pendingChecks.truncateTo(keptPending)
        for (i in rows.indices) {
            val target = remap[i]
            if (target >= 0 && target != i) rows[target] = rows[i]
        }
        while (rows.size > survivors) rows.removeAt(rows.size - 1)
        retiredCount = 0
    }

    private fun logSlack(rowId: Int, oldSlack: Long) {
        if (!state.undoLogging) return
        undoRowId.add(rowId)
        undoOldValue.add(oldSlack)
    }

    private fun logPrefix(rowId: Int, oldPrefix: Int) {
        if (!state.undoLogging) return
        undoRowId.add(rowId.inv())
        undoOldValue.add(oldPrefix.toLong())
    }

    private fun commitUndoFrame(startUndo: Int) {
        if (undoRowId.size > startUndo) {
            undoFrameStart.add(startUndo)
            state.logReversible(this)
        }
    }

    override fun restore() {
        val frameIdx = undoFrameStart.size - 1
        val target = undoFrameStart[frameIdx]
        undoFrameStart.truncateTo(frameIdx)
        var i = undoRowId.size - 1
        while (i >= target) {
            val encoded = undoRowId[i]
            if (encoded != RETIRED_UNDO) {
                val value = undoOldValue[i]
                if (encoded >= 0) {
                    rows[encoded].slack = value
                } else {
                    rows[encoded.inv()].prefix = value.toInt()
                }
            }
            i--
        }
        undoRowId.truncateTo(target)
        undoOldValue.truncateTo(target)
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.owned(this, OBJECT_BYTES, true)
        sample.ownedReferences(rows, rows.size.toLong(), true)
        sample.ownedReferences(watches, watches.size.toLong(), true)
        sample.owned(watchHasRetired, watchHasRetired.size.toLong(), true)
        sample.owned(unsyncedBaseRows.borrowBackingArray(),
            unsyncedBaseRows.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, true)
        sample.owned(pendingChecks.borrowBackingArray(),
            pendingChecks.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, true)
        sample.owned(undoRowId.borrowBackingArray(),
            undoRowId.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, true)
        sample.owned(undoOldValue.borrowBackingArray(),
            undoOldValue.borrowBackingArray().size.toLong() * Long.SIZE_BYTES, true)
        sample.owned(undoFrameStart.borrowBackingArray(),
            undoFrameStart.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, true)
        for (list in watches) {
            if (list == null) continue
            sample.step()
            val arr = list.borrowBackingArray()
            sample.owned(arr, arr.size.toLong() * Long.SIZE_BYTES, true)
        }
        for (row in rows) {
            sample.step()
            val protected = row.permanent || row.reasonRefCount > 0
            sample.owned(row, ROW_BYTES, protected)
            if (row.retired) continue
            sample.owned(row.literals, row.literals.size.toLong() * Int.SIZE_BYTES, protected)
            row.compactWeights?.let { sample.owned(it, it.size.toLong() * Long.SIZE_BYTES, protected) }
            row.exactWeights?.let { ws ->
                sample.ownedReferences(ws, ws.size.toLong(), protected)
                for (w in ws) sample.owned(w, 32L + (w.magnitudeBitLength().toLong() + 7) / 8, protected)
            }
            row.exactLimit?.let { sample.owned(it, 32L + (it.magnitudeBitLength().toLong() + 7) / 8, protected) }
            row.exactDegree?.let { sample.owned(it, 32L + (it.magnitudeBitLength().toLong() + 7) / 8, protected) }
        }
    }

    private fun stopRequested(cancellation: ExecutionControl, count: Int): Boolean {
        if (cancellation === ExecutionControl.Never) return false
        val due = cancellation.stopPolling?.due(1) ?: ((count and NATIVE_CANCEL_POLL_MASK) == 0)
        return due && cancellation()
    }

    internal companion object {
        const val NATIVE_PB_FACTOR_BASE = -10
        private const val RETIRED_UNDO = Int.MIN_VALUE
        private const val OBJECT_BYTES = 128L
        private const val ROW_BYTES = 96L

        fun isNativePbFactor(fid: Int): Boolean = fid <= NATIVE_PB_FACTOR_BASE
        fun rowIdOfFactor(fid: Int): Int = NATIVE_PB_FACTOR_BASE - fid

        private fun packPosting(rowId: Int, termIndex: Int): Long =
            (termIndex.toLong() shl 32) or (rowId.toLong() and 0xFFFFFFFFL)
    }
}
