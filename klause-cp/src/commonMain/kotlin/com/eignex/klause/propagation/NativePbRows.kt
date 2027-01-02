package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ClauseTier
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.solver.search.OWN_ORIGIN
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Native-lane storage for learned pseudo-Boolean rows `Σ weights(k)·literals(k) ≥ degree`.
// Compact word-width rows propagate via trailed slack over static per-literal postings and descending weights;
// wide rows fall back to exact sums. Logical retirement clears payloads and compacts postings lazily on touch.
@InternalKlauseApi
class NativePbRows internal constructor(
    state: PropagationState,
    private val engine: NativeSatState,
) : PbSlackRows<NativePbRows.Row>(state) {

    @InternalKlauseApi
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

    private class ExactScan(val row: Row, val trailSize: Int, val next: Int, val falseWeight: BigInt, val prefix: Int)
    private var exactScan: ExactScan? = null

    private var bindingFloor = -1
    private var lastConflictExcess = 0L

    val count: Int get() = rows.size

    fun overCap(cap: Int): Boolean = activePostings > postingCap(cap) || activeCount > cap

    internal fun addRow(
        literals: IntArray,
        lbd: Int,
        permanent: Boolean,
        origin: Int,
        compactWeights: LongArray? = null,
        compactDegree: Long = 0L,
        compactLimit: Long = 0L,
        exactWeights: Array<BigInt>? = null,
        exactDegree: BigInt? = null,
        exactLimit: BigInt? = null,
    ): Int {
        val bcpHead = engine.bcpHead
        val slack = if (compactWeights == null) 0L else {
            computeCompactSlack(literals, compactWeights, compactLimit, bcpHead, interruptible = true)
        }
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Constructed)
        val rowId = rows.size
        val row = Row(
            literals, compactWeights, exactWeights, compactLimit, compactDegree,
            compactWeights?.firstOrNull() ?: 0L, exactLimit, exactDegree, lbd, permanent, origin,
            state.nextLearnedAdmissionKey++, slack,
            baseTrailPos = if (state.levelToDecisionVar.size == 0) 0 else bcpHead,
        )
        state.checkBindingCurrent()
        rows.add(row)
        state.admittedPbRows++
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Admitted)
        state.learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Asserted)
        postRow(rowId, row, row.literals)
        if (bcpHead == state.boolPinOrder.size) {
            val wasCancelled = state.runCancelled
            if (!checkRowImmediate(rowId, row, state.finiteWork.cancellation)) {
                if (!wasCancelled && state.runCancelled) {
                    enqueuePendingCheck(rowId, row)
                } else {
                    engine.notePbConflict()
                }
            }
        } else {
            enqueuePendingCheck(rowId, row)
        }
        return NATIVE_PB_FACTOR_BASE - rowId
    }

    private fun computeCompactSlack(
        literals: IntArray,
        weights: LongArray,
        limit: Long,
        bcpHead: Int,
        interruptible: Boolean,
    ): Long = slackBelow(literals, weights, limit, bcpHead, interruptible) {
        boolTruth[Lit.variable(it)].toInt() == 1 + (it and 1)
    }

    fun checkPending(cancellation: ExecutionControl): Boolean {
        if (!drainPendingChecks { rowId, row -> checkRowImmediate(rowId, row, cancellation) }) return false
        return suspendedLiteral == Lit.NONE || propagateFalse(suspendedLiteral, null, cancellation)
    }

    private fun checkRowImmediate(rowId: Int, row: Row, cancellation: ExecutionControl): Boolean {
        if (row.isCompact) {
            val slack = row.slack
            if (slack < 0L) return recordConflict(rowId, row, -slack - 1L)
            if (row.size > 0 && row.compactMaxWeight > slack) {
                undoFrame { return pinCompactHeavierThan(rowId, row, slack, cancellation) }
            }
            return true
        }
        return propagateExactRow(rowId, row, cancellation)
    }

    // The SAT trail head already includes this literal, including when a sweep resumes.
    fun propagateFalse(falseLit: Int, truthPage: ByteArray?, cancellation: ExecutionControl): Boolean = sweepPostings(
        falseLit, cancellation, floor = 0,
        weightsOf = { it.compactWeights },
        recordConflict = { rowId, row, excess -> recordConflict(rowId, row, excess) },
        pinHeavierThan = { rowId, row, slack -> pinCompactHeavierThan(rowId, row, slack, cancellation) },
        propagateExact = { rowId, row -> propagateExactRow(rowId, row, cancellation) },
    )

    private fun pinCompactHeavierThan(
        rowId: Int,
        row: Row,
        slack: Long,
        cancellation: ExecutionControl,
    ): Boolean {
        val lits = row.literals
        val weights = checkNotNull(row.compactWeights)
        return advancePrefix(rowId, row, weights, slack, cancellation, floor = 0) { term, weight ->
            val lit = lits[term]
            if (boolTruth[Lit.variable(lit)].toInt() == 0) pinFromRow(rowId, term, lit, weight - slack - 1L)
        }
    }

    private fun propagateExactRow(rowId: Int, row: Row, cancellation: ExecutionControl): Boolean {
        val lits = row.literals
        val weights = checkNotNull(row.exactWeights)
        val limit = checkNotNull(row.exactLimit)
        // A new pin between slices may change the sum. Retraction invalidates even a same-size trail.
        val scan = exactScan?.takeIf { it.row === row && it.trailSize == state.boolPinOrder.size }
        exactScan = null
        var falseWeight = scan?.falseWeight ?: BIG_ZERO
        for (k in (scan?.next ?: 0) until lits.size) {
            if (state.work >= state.workLimit || stopRequested(cancellation, k, floor = 0)) {
                exactScan = ExactScan(row, state.boolPinOrder.size, k, falseWeight, 0)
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
        for (k in (scan?.prefix ?: 0) until lits.size) {
            val w = weights[k]
            if (w <= slack) break
            if (state.work >= state.workLimit || stopRequested(cancellation, k, floor = 0)) {
                exactScan = ExactScan(row, state.boolPinOrder.size, lits.size, falseWeight, k)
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
        state.pinFreshBool(Lit.variable(lit), Lit.isPositive(lit), reason)
    }

    private fun recordConflict(rowId: Int, row: Row, excess: Long): Boolean {
        markUsed(rowId)
        lastConflictExcess = excess
        state.nativeConflictPbRow = rowId
        state.nativeCutoffConflict = false
        state.nativeConflictReason = null
        state.nativeConflictClause = -1
        state.conflictLevels = falseLevels(row.literals) { boolTruth[Lit.variable(it)].toInt() == 1 + (it and 1) }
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
        val compactWeights = row.compactWeights
        val exactWeights = row.exactWeights
        return explainPbRow(
            state, row.literals, excludedTerm, excess, atTrail, atLevel,
            isFalse = { boolTruth[Lit.variable(it)].toInt() == 1 + (it and 1) },
            weightAt = {
                if (compactWeights != null) {
                    compactWeights[it]
                } else {
                    val weight = checkNotNull(exactWeights)[it]
                    if (weight.fitsLong()) weight.toLongExact() else -1L
                }
            },
        )
    }

    internal fun loadArithmeticReason(rowId: Int, target: PbAccumulator, budget: ArithmeticLearningBudget): Boolean {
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
        if (!row.used) {
            state.learnedPolicy.importUses.note(row.origin)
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

    internal fun exportGlue(export: GlueExport, cancelled: () -> Boolean, minAdmissionKey: Long): Boolean {
        if (export.maxLen <= 0) return true
        for (i in firstRowAtLeast(minAdmissionKey) until rows.size) {
            if (cancelled()) return false
            val row = rows[i]
            if (row.retired || (export.skipPermanent && row.permanent) || row.origin != OWN_ORIGIN) continue
            if (row.lbd > export.maxLbd) continue
            val compact = row.compactWeights
            val ok = if (compact != null) {
                export.row(row.literals, compact, row.compactDegree, row.compactLimit, row.lbd)
            } else {
                export.row(
                    row.literals, checkNotNull(row.exactWeights), checkNotNull(row.exactDegree),
                    checkNotNull(row.exactLimit), row.lbd,
                )
            }
            if (!ok) return false
        }
        return true
    }

    private fun firstRowAtLeast(minAdmissionKey: Long): Int =
        partitionPoint(0, rows.size) { rows[it].admissionKey < minAdmissionKey }

    fun onRetraction(newTrailSize: Int, newLevel: Int) {
        exactScan = null
        retractRows(newTrailSize, newLevel) { rowId, row ->
            val weights = row.compactWeights
            if (weights != null) {
                val slack = computeCompactSlack(
                    row.literals, weights, row.compactLimit, newTrailSize, interruptible = false,
                )
                resetSlack(rowId, row, slack, row.compactMaxWeight)
            } else {
                enqueuePendingCheck(rowId, row)
            }
        }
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
        if (exactScan?.row === row) exactScan = null
        if (row.retired) return
        retirePostings(row, row.literals)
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

    internal companion object {
        const val NATIVE_PB_FACTOR_BASE = -10

        fun isNativePbFactor(fid: Int): Boolean = fid <= NATIVE_PB_FACTOR_BASE
        fun rowIdOfFactor(fid: Int): Int = NATIVE_PB_FACTOR_BASE - fid
    }
}
