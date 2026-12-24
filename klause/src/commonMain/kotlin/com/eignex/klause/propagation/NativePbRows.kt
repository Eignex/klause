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
internal class NativePbRows(state: PropagationState) : PbSlackRows<NativePbRows.Row>(state) {

    class Row(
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
        slack: Long,
        baseTrailPos: Int,
    ) : PbSlackRow(slack, prefix = 0, baseTrailPos) {
        var tier: ClauseTier = ClauseTier.UNSET
        var used: Boolean = false
        var consumed: Boolean = false
        var reasonRefCount: Int = 0
        val isCompact: Boolean get() = compactWeights != null
        val size: Int get() = literals.size
    }

    private val boolTruth = checkNotNull(state.assignments.nativeTruth)
    private val reasons = state.booleanReasons

    private var peerImports = 0
    private var consumedPeerImports = 0
    private var bindingFloor = -1
    private var lastConflictExcess = 0L

    val count: Int get() = rows.size
    val peerImportCount: Int get() = peerImports
    val consumedPeerImportCount: Int get() = consumedPeerImports

    fun overCap(cap: Int): Boolean = activePostings > postingCap(cap) || activeCount > cap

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
        var total = 0L
        for (i in 0 until n) total += weights[i]
        val (sortedWeights, sortedLits) = PbSlackRows.sortDescending(weights, literals)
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
            baseTrailPos = basePos,
        )
        return registerRow(rowId, row, bcpHead)
    }

    private fun registerRow(rowId: Int, row: Row, bcpHead: Int): Int {
        state.checkBindingCurrent()
        rows.add(row)
        if (row.origin >= 0) peerImports++
        state.admittedPbRows++
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Admitted)
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Asserted)
        postRow(rowId, row, row.literals)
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

    fun checkPending(cancellation: ExecutionControl): Boolean {
        if (pendingChecks.size == 0) return true
        var i = 0
        while (i < pendingChecks.size) {
            val rowId = pendingChecks[i++]
            val row = rows[rowId]
            row.inPendingCheck = false
            if (row.retired) continue
            if (!checkRowImmediate(rowId, row, cancellation)) {
                if (state.runCancelled) {
                    // Re-queue this row and all remaining rows so the next pass completes them.
                    row.inPendingCheck = true
                    var write = 0
                    pendingChecks[write++] = rowId
                    while (i < pendingChecks.size) pendingChecks[write++] = pendingChecks[i++]
                    pendingChecks.truncateTo(write)
                } else {
                    for (j in i until pendingChecks.size) rows[pendingChecks[j]].inPendingCheck = false
                    pendingChecks.clear()
                }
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
            if (stopRequested(cancellation, visited++, floor = 0)) {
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
            if (stopRequested(cancellation, k, floor = 0)) {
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
            if (stopRequested(cancellation, k, floor = 0)) {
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
        state.currentFactor = NATIVE_PB_FACTOR_BASE - rowId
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
            if (row.origin >= 0) consumedPeerImports++
        }
        if (!row.used) {
            state.nativeEngine?.importUses?.note(row.origin)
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

    fun exportGlue(
        maxLbd: Int,
        maxLen: Int,
        skipPermanent: Boolean,
        initialTokens: LongArray,
        alreadyShared: ((Long) -> Boolean?)?,
        cancelled: () -> Boolean,
        out: MutableList<SharedClause>,
    ): Boolean {
        if (maxLen <= 0) return true
        var tokens = initialTokens
        for (i in rows.indices) {
            if (cancelled()) return false
            val row = rows[i]
            if (row.retired || (skipPermanent && row.permanent) || row.origin != OWN_ORIGIN) continue
            if (row.lbd > maxLbd || row.size == 0) continue
            val need = minOf(row.size, maxLen)
            if (tokens.size < need) tokens = LongArray(need)
            val compact = row.compactWeights
            val ok = if (compact != null) {
                exportCompactPbRow(
                    row.literals, compact, row.compactDegree, row.compactLimit,
                    row.lbd, maxLen, tokens, alreadyShared, out,
                )
            } else {
                exportExactPbRow(
                    row.literals, checkNotNull(row.exactWeights), checkNotNull(row.exactDegree),
                    checkNotNull(row.exactLimit), row.lbd, maxLen, tokens, alreadyShared, out,
                )
            }
            if (!ok) return false
        }
        return true
    }

    fun onRetraction(newTrailSize: Int, newLevel: Int) {
        var keptPending = 0
        for (i in 0 until pendingChecks.size) {
            val id = pendingChecks[i]
            val row = rows[id]
            if (!row.retired) {
                pendingChecks[keptPending++] = id
            } else {
                row.inPendingCheck = false
            }
        }
        pendingChecks.truncateTo(keptPending)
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
        val postingCap = postingCap(cap)
        val overPosting = activePostings > postingCap || activeCount > cap
        if (!overPosting && retiredPerMille == 0) {
            if (retiredCount > 0 && retiredCount * 2 >= rows.size) compactAtRoot()
            return 0
        }
        val targetPostings = if (overPosting) (postingCap / PB_POSTING_REDUCE_DIVISOR).coerceAtLeast(1L) else postingCap
        val targetCount = if (overPosting) (cap / 2).coerceAtLeast(1) else cap
        val candidates = PbReductionCandidates(glueThreshold)
        val active = activeRowIds()
        for (i in 0 until active.size) {
            val rowId = active[i]
            val row = rows[rowId]
            if (row.permanent || row.reasonRefCount > 0) continue
            val used = row.used
            var tier: ClauseTier? = null
            if (tiered) {
                tier = row.tier.resolved(row.lbd, glueThreshold, midThreshold)
                row.tier = tier.afterReduction(used)
            }
            row.used = false
            candidates.add(rowId, row.lbd, used, tier)
        }
        var retired = 0
        fun targetMet() = activePostings <= targetPostings && activeCount <= targetCount
        fun drain(ids: IntArrayList, minimumDrop: Int) {
            if (minimumDrop == 0 && targetMet()) return
            sortWorstFirst(ids)
            for (i in 0 until ids.size) {
                if (i >= minimumDrop && targetMet()) break
                retireRow(rows[ids[i]])
                retired++
            }
        }
        val idle = candidates.idle
        drain(idle, minimumDrop = ((idle.size.toLong() * retiredPerMille + 999L) / 1000L).toInt())
        drain(candidates.overflow, minimumDrop = 0)
        drain(candidates.core, minimumDrop = 0)
        if (retiredCount > 0 && retiredCount * 2 >= rows.size) compactAtRoot()
        return retired
    }

    override fun compareWorstFirst(a: Row, b: Row): Int {
        val lbd = b.lbd.compareTo(a.lbd)
        if (lbd != 0) return lbd
        val size = b.size.compareTo(a.size)
        return if (size != 0) size else a.admissionKey.compareTo(b.admissionKey)
    }

    private fun retireRow(row: Row) {
        if (row.retired) return
        retirePostings(row, row.literals)
        if (row.origin >= 0) {
            peerImports--
            if (row.consumed) consumedPeerImports--
        }
        row.literals = emptyIntArray()
        row.compactWeights = null
        row.exactWeights = null
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Retired)
    }

    // Compacts retired row slots at level 0 and remaps any root-level PB reason references.
    private fun compactAtRoot() {
        if (state.levelToDecisionVar.size != 0 || bindingFloor >= 0 || state.nativeConflictPbRow >= 0) return
        val remap = IntArray(rows.size) { -1 }
        var survivors = 0
        for (i in rows.indices) {
            state.work++
            if (!rows[i].retired) remap[i] = survivors++
        }
        if (survivors == rows.size) return
        reasons.remapNativePbFactors(remap) { state.work++ }
        compactRows(remap, survivors)
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        ownColumns(sample, protected = true)
        for (list in watches) {
            if (list == null) continue
            sample.step()
            sample.ownedArray(list, true)
        }
        for (row in rows) {
            sample.step()
            val protected = row.permanent || row.reasonRefCount > 0
            sample.owned(row, ROW_BYTES, protected)
            if (row.retired) continue
            sample.ownedArray(row.literals, protected)
            row.compactWeights?.let { sample.ownedArray(it, protected) }
            row.exactWeights?.let { ws ->
                sample.ownedReferences(ws, ws.size.toLong(), protected)
                for (w in ws) sample.owned(w, 32L + (w.magnitudeBitLength().toLong() + 7) / 8, protected)
            }
            row.exactLimit?.let { sample.owned(it, 32L + (it.magnitudeBitLength().toLong() + 7) / 8, protected) }
            row.exactDegree?.let { sample.owned(it, 32L + (it.magnitudeBitLength().toLong() + 7) / 8, protected) }
        }
    }

    internal companion object {
        const val NATIVE_PB_FACTOR_BASE = -10
        private const val ROW_BYTES = 96L

        fun isNativePbFactor(fid: Int): Boolean = fid <= NATIVE_PB_FACTOR_BASE
        fun rowIdOfFactor(fid: Int): Int = NATIVE_PB_FACTOR_BASE - fid
    }
}
