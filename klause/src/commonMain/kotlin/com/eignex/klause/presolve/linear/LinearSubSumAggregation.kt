package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.CandidateSweep
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixExecution
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixReadBatch
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.MatrixWorkers
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.SweepResume
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.IntLongLookup
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.subExact
import kotlin.math.abs

// Resumable state for matrix sparsification across short work grants, retaining equality magnitudes,
// cost estimates, premise pivots, candidate scans and active row-subtraction cursors while the matrix
// stays free of external edits.
internal class SparsifyResume : SweepResume() {
    private val prepStop = MatrixChangeCursor()
    internal var prepInitialized: Boolean = false

    // Phase 1: equality scan and safe coefficient magnitudes.
    internal var eqScanSlotCount: Int = 0
    internal var eqScanNextSlot: Int = 0
    internal var eqMagRowRef: MatrixRow.LongRow? = null
    internal var eqMagTermIdx: Int = 0
    internal var eqMagAcc: Long = 0L
    internal val equalities = IntArrayList()
    internal val equalityMagnitudes = LongArrayList()
    internal var eqScanDone: Boolean = false

    // Phase 2: cheapest-first cost estimates.
    internal var estimates: LongArray = LongArray(0)
    internal var estEqIdx: Int = 0
    internal var estTermIdx: Int = 0
    internal var estAcc: Long = 0L
    internal var estDone: Boolean = false
    internal val eqIndexBySlot = MutableIntIntMap()

    // Per-sweep sets retained across grants of one sweep.
    internal val rewritten = IntHashSet()
    internal val retained = IntHashSet()

    // Active premise state.
    internal var activePremiseSlot: Int = -1
    internal var activeEqRowRef: MatrixRow.LongRow? = null
    internal var activeEqMag: Long = 0L
    internal val pivots = MutableIntLongMap()
    internal var pivotTermIdx: Int = 0
    internal var pivotsDone: Boolean = false
    internal val seen = IntHashSet()
    internal var premiseTermIdx: Int = 0

    // Cached candidate posting snapshot for (activePremiseSlot, candTermIdx).
    internal var candTermIdx: Int = -1
    internal val candidates = IntArrayList()
    internal var candCollectIdx: Int = 0
    internal var candCollectListSize: Int = 0
    internal var candCollectDone: Boolean = false
    internal val candCollectCursor = MatrixChangeCursor()
    internal var candIdx: Int = 0

    internal val target = SparsifyTarget()

    override val hasPending: Boolean
        get() = super.hasPending || prepInitialized

    fun isValidFor(matrix: PresolveMatrix): Boolean =
        prepInitialized && matrix.changeLog.unchangedSince(prepStop, ints = true)

    fun startPrep(matrix: PresolveMatrix) {
        clear()
        prepInitialized = true
        eqScanSlotCount = matrix.slotCount
        matrix.syncCursor(prepStop)
    }

    fun recordPrepStop(matrix: PresolveMatrix) {
        matrix.syncCursor(prepStop)
    }

    fun beginPremise(slot: Int, eqRow: MatrixRow.LongRow, eqMag: Long) {
        clearPremise()
        activePremiseSlot = slot
        activeEqRowRef = eqRow
        activeEqMag = eqMag
    }

    fun clearCandidates() {
        candTermIdx = -1
        candidates.clear()
        candCollectIdx = 0
        candCollectListSize = 0
        candCollectDone = false
        candCollectCursor.reset()
        candIdx = 0
    }

    fun clearPremise() {
        activePremiseSlot = -1
        activeEqRowRef = null
        activeEqMag = 0L
        pivots.clear()
        pivotTermIdx = 0
        pivotsDone = false
        seen.clear()
        premiseTermIdx = 0
        clearCandidates()
        target.clear()
    }

    override fun clear() {
        super.clear()
        prepStop.reset()
        prepInitialized = false
        eqScanSlotCount = 0
        eqScanNextSlot = 0
        eqMagRowRef = null
        eqMagTermIdx = 0
        eqMagAcc = 0L
        equalities.clear()
        equalityMagnitudes.clear()
        eqScanDone = false
        estimates = LongArray(0)
        estEqIdx = 0
        estTermIdx = 0
        estAcc = 0L
        estDone = false
        eqIndexBySlot.clear()
        rewritten.clear()
        retained.clear()
        clearPremise()
    }
}

// Only this scratch and the work meter change while testing one target against a fixed premise.
internal class SparsifyTarget {
    internal data class RatioKey(val scale: Long, val multiplier: Long)

    internal var activeTargetSlot: Int = -1
    internal var activeTargetRowRef: MatrixRow.LongRow? = null
    internal var targetMagTermIdx: Int = 0
    internal var targetMagAcc: Long = 0L
    internal var targetMagDone: Boolean = false

    internal val ratioCounts = LinkedHashMap<RatioKey, Int>()
    internal var ratioTermIdx: Int = 0
    internal var ratioCountDone: Boolean = false
    internal val orderedScales = LongArrayList()
    internal val orderedMultipliers = LongArrayList()
    internal var ratioIdx: Int = 0

    // Active row-subtraction merge cursor.
    internal var subActive: Boolean = false
    internal var subI: Int = 0
    internal var subJ: Int = 0
    internal var subFillIn: Int = 0
    internal val subOutRefs = IntArrayList()
    internal val subOutCoeffs = LongArrayList()

    fun begin(slot: Int, targetRow: MatrixRow.LongRow) {
        clear()
        activeTargetSlot = slot
        activeTargetRowRef = targetRow
    }

    fun beginSubtract() {
        subActive = true
        subI = 0
        subJ = 0
        subFillIn = 0
        subOutRefs.clear()
        subOutCoeffs.clear()
    }

    fun clearSubtract() {
        subActive = false
        subI = 0
        subJ = 0
        subFillIn = 0
        subOutRefs.clear()
        subOutCoeffs.clear()
    }

    fun clear() {
        activeTargetSlot = -1
        activeTargetRowRef = null
        targetMagTermIdx = 0
        targetMagAcc = 0L
        targetMagDone = false
        ratioCounts.clear()
        ratioTermIdx = 0
        ratioCountDone = false
        orderedScales.clear()
        orderedMultipliers.clear()
        ratioIdx = 0
        clearSubtract()
    }
}

// The contracting counterpart of `AffineSingletons`: given a definition y = B + sum(A_j * x_j), a row containing
// the whole sub-sum at a common multiplier k has k * sum(A_j * x_j) replaced by k * y, shrinking its arity.
// The definition is retained, so the rewrite is solution-set preserving and needs no reconstruction.
internal object LinearSubSumAggregation {

    private class Work(private val cancellation: ExecutionControl) {
        var visits = 0L
            private set
        var stopped = false
            private set

        // Worker visits are already charged. Include them only in the cadence of the next serial poll.
        fun advance(visited: Long) {
            visits += visited
        }

        fun visit(): Boolean {
            if (stopped) return false
            if ((visits and SUB_SUM_CANCEL_POLL_MASK) == 0L && cancellation()) {
                stopped = true
                return false
            }
            visits++
            cancellation.charge(1L)
            return true
        }
    }

    // y = b + sum(form(x_j) * x_j); defSlot keeps the equality from being rewritten against itself.
    private class Definition(
        val defSlot: Int,
        val y: Int,
        val b: Long,
        val form: SparseLongRow,
    )

    // --- Matrix-native sub-sum aggregation ---

    fun aggregateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        resume: SweepResume = SweepResume(),
    ): MatrixPassResult {
        matrix.resultWithoutPass(cursor, control, empty = matrix.numIntVars < 3, resuming = resume.hasPending)
            ?.let { return it }

        val work = Work(control)
        val definitions = collectMatrixDefinitions(matrix, work)
        if (work.stopped) return MatrixPassResult.INTERRUPTED
        if (definitions.isEmpty()) {
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val occ = matrix.occurrences
        // Order definitions cheapest-first so dense blocks cannot starve independent cheap reductions.
        val anchors = IntArray(definitions.size) { -1 }
        val estimates = LongArray(definitions.size) { Long.MAX_VALUE }
        for (i in definitions.indices) {
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            val def = definitions[i]
            val anchorVar = rarestPartnerVar(def, occ, work) ?: continue
            val anchorDegree = occ.intDegree(anchorVar)
            if (anchorDegree <= 1) continue
            anchors[i] = anchorVar
            estimates[i] = anchorDegree.toLong() * (3L + 2L * (def.form.size + 1L) + def.form.size)
        }
        val defIndexBySlot = MutableIntIntMap(definitions.size)
        for (i in definitions.indices) defIndexBySlot.put(definitions[i].defSlot, i)
        val sweep = resume.begin(matrix, ints = true) { cheapestFirst(estimates) { definitions[it].defSlot } }

        val rewritten = IntHashSet()
        val retainedDefinitions = IntHashSet()
        val completed = sweep.visitAll { defSlot ->
            if (!work.visit()) return@visitAll false
            val idx = defIndexBySlot.getOrDefault(defSlot, -1)
            if (idx < 0) return@visitAll true
            val def = definitions[idx]
            val anchorVar = anchors[idx]
            if (anchorVar < 0 || def.defSlot in rewritten) return@visitAll true
            val candidates = matrix.liveIntSlots(anchorVar, ExecutionControl.Never)
            for (targetSlot in candidates) {
                if (!work.visit()) break
                if (targetSlot == def.defSlot || targetSlot in rewritten || targetSlot in retainedDefinitions) {
                    continue
                }
                val row = matrix.rowOrNull(targetSlot) ?: continue
                if (!isExactIntMatrixRow(row, matrix.columns)) continue
                PresolveMatrix.recordRowVisit(control, 1L)
                val longRow = row as MatrixRow.LongRow
                val k = matchMatrixMultiplier(longRow, def, work) ?: continue
                val replacement = rewriteMatrixRow(longRow, def, k, matrix.columns, work) ?: continue
                matrix.replaceRow(
                    targetSlot, replacement, foldSingleVar = false, control = ExecutionControl.Never,
                )
                rewritten.add(targetSlot)
                retainedDefinitions.add(def.defSlot)
                sweep.markChanged()
            }
            !work.stopped
        }
        return resume.end(matrix, cursor, sweep, completed)
    }

    private inline fun cheapestFirst(estimates: LongArray, slotAt: (Int) -> Int): IntArray {
        val order = argsortBy(estimates.size) { a, b ->
            val cmp = estimates[a].compareTo(estimates[b])
            if (cmp != 0) cmp else slotAt(a).compareTo(slotAt(b))
        }
        return IntArray(order.size) { slotAt(order[it]) }
    }

    // --- Matrix-native row sparsification ---

    fun sparsifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        resume: SparsifyResume = SparsifyResume(),
        execution: MatrixExecution? = null,
    ): MatrixPassResult {
        matrix.resultWithoutPass(cursor, control, empty = matrix.numIntVars < 1, resuming = resume.hasPending)
            ?.let { return it }

        val maxScale = matrix.tuning.subSumMaxScale
        val work = Work(control)
        if (!resume.isValidFor(matrix)) resume.startPrep(matrix)

        if (!resume.eqScanDone && !scanSparsifiableEqualities(matrix, control, work, resume)) {
            resume.recordPrepStop(matrix)
            return MatrixPassResult.INTERRUPTED
        }
        if (resume.equalities.isEmpty()) {
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }
        if (!resume.estDone && !estimateSparsifyCosts(matrix, work, resume)) {
            resume.recordPrepStop(matrix)
            return MatrixPassResult.INTERRUPTED
        }

        val sweep = resume.begin(matrix, ints = true) { cheapestFirst(resume.estimates) { resume.equalities[it] } }
        fun visit(workers: MatrixWorkers?): Boolean {
            val batch = MatrixReadBatch(matrix, workers)
            return sweep.visitAll { premiseSlot ->
                visitSparsifyPremise(matrix, batch, control, work, resume, premiseSlot, maxScale, sweep)
            }
        }
        val completed = execution?.run(control, matrix.tuning, matrix.liveRowCount, ::visit) ?: visit(null)
        // A refuted matrix leaves nothing to resume.
        val done = completed || matrix.infeasible
        val result = resume.end(matrix, cursor, sweep, done)
        if (!done) resume.recordPrepStop(matrix)
        return result
    }

    @Suppress("ReturnCount")
    private fun scanSparsifiableEqualities(
        matrix: PresolveMatrix,
        control: ExecutionControl,
        work: Work,
        resume: SparsifyResume,
    ): Boolean {
        while (resume.eqScanNextSlot < resume.eqScanSlotCount) {
            val slot = resume.eqScanNextSlot
            if (resume.eqMagRowRef == null) {
                if (!matrix.isLive(slot)) {
                    resume.eqScanNextSlot = slot + 1
                    continue
                }
                if (!work.visit()) return false
                val row = matrix.rowOrNull(slot)
                if (!isSparsifiableEquality(row, matrix.columns)) {
                    resume.eqScanNextSlot = slot + 1
                    continue
                }
                PresolveMatrix.recordRowVisit(control, 1L)
                resume.eqMagRowRef = row as MatrixRow.LongRow
                resume.eqMagTermIdx = 0
                resume.eqMagAcc = 0L
            }
            val longRow = checkNotNull(resume.eqMagRowRef)
            var safe = true
            while (resume.eqMagTermIdx < longRow.size) {
                if (!work.visit()) return false
                val c = longRow.coeffs[resume.eqMagTermIdx]
                if (!withinGuard(c)) {
                    safe = false
                    break
                }
                resume.eqMagAcc = maxOf(resume.eqMagAcc, abs(c))
                resume.eqMagTermIdx++
            }
            if (safe) {
                resume.equalities.add(slot)
                resume.equalityMagnitudes.add(resume.eqMagAcc)
            }
            resume.eqMagRowRef = null
            resume.eqMagTermIdx = 0
            resume.eqMagAcc = 0L
            resume.eqScanNextSlot = slot + 1
        }
        resume.eqScanDone = true
        return true
    }

    private fun estimateSparsifyCosts(
        matrix: PresolveMatrix,
        work: Work,
        resume: SparsifyResume,
    ): Boolean {
        val occ = matrix.occurrences
        val count = resume.equalities.size
        if (resume.estimates.size != count) {
            resume.estimates = LongArray(count) { Long.MAX_VALUE }
            resume.estEqIdx = 0
            resume.estTermIdx = 0
            resume.estAcc = 0L
        }
        while (resume.estEqIdx < count) {
            val e = resume.estEqIdx
            val eqRow = matrix.rowOrNull(resume.equalities[e]) as? MatrixRow.LongRow
            if (eqRow == null) {
                resume.estEqIdx = e + 1
                resume.estTermIdx = 0
                resume.estAcc = 0L
                continue
            }
            while (resume.estTermIdx < eqRow.size) {
                if (!work.visit()) return false
                val deg = occ.intDegree(Term.intVar(eqRow.refs[resume.estTermIdx])).toLong()
                resume.estAcc += deg * (1L + 2L * eqRow.size)
                resume.estTermIdx++
            }
            resume.estimates[e] = resume.estAcc
            resume.estEqIdx = e + 1
            resume.estTermIdx = 0
            resume.estAcc = 0L
        }
        resume.eqIndexBySlot.clear()
        for (e in 0 until count) resume.eqIndexBySlot.put(resume.equalities[e], e)
        resume.estDone = true
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun visitSparsifyPremise(
        matrix: PresolveMatrix,
        batch: MatrixReadBatch,
        control: ExecutionControl,
        work: Work,
        resume: SparsifyResume,
        premiseSlot: Int,
        maxScale: Long,
        sweep: CandidateSweep,
    ): Boolean {
        val liveEqRow = matrix.rowOrNull(premiseSlot) as? MatrixRow.LongRow
        val resumingPremise = resume.activePremiseSlot == premiseSlot &&
            liveEqRow != null &&
            resume.activeEqRowRef === liveEqRow
        if (!resumingPremise) {
            if (!work.visit()) return false
            val e = resume.eqIndexBySlot.getOrDefault(premiseSlot, -1)
            if (e < 0 || premiseSlot in resume.rewritten || liveEqRow == null) return true
            resume.beginPremise(premiseSlot, liveEqRow, resume.equalityMagnitudes[e])
        }
        val eqRow = checkNotNull(resume.activeEqRowRef)
        val eqMag = resume.activeEqMag
        if (!resume.pivotsDone) {
            while (resume.pivotTermIdx < eqRow.size) {
                if (!work.visit()) return false
                val t = resume.pivotTermIdx++
                resume.pivots.put(Term.intVar(eqRow.refs[t]), eqRow.coeffs[t])
            }
            resume.pivotsDone = true
        }
        while (resume.premiseTermIdx < eqRow.size) {
            if (matrix.infeasible) return false
            val term = resume.premiseTermIdx
            val variable = Term.intVar(eqRow.refs[term])
            if (!ensureSparsifyCandidates(matrix, resume, premiseSlot, eqRow, term, variable, work)) return false
            val completed = scanSparsifyCandidates(
                matrix, batch, control, work, resume, premiseSlot, eqRow, eqMag, maxScale, sweep,
            )
            if (!completed) return false
            resume.clearCandidates()
            resume.premiseTermIdx = term + 1
        }
        resume.clearPremise()
        return !work.stopped && !matrix.infeasible
    }

    @Suppress("LongParameterList")
    private fun ensureSparsifyCandidates(
        matrix: PresolveMatrix,
        resume: SparsifyResume,
        premiseSlot: Int,
        eqRow: MatrixRow.LongRow,
        term: Int,
        variable: Int,
        work: Work,
    ): Boolean {
        if (resume.candTermIdx != term) {
            resume.clearCandidates()
            resume.target.clear()
            resume.candTermIdx = term
        }
        if (resume.candCollectDone) return true
        val raw = matrix.occurrences.rawIntSlotList(variable)
        val canResume = resume.candCollectIdx > 0 &&
            matrix.changeLog.unchangedSince(resume.candCollectCursor) &&
            raw != null &&
            raw.size == resume.candCollectListSize
        val list = if (canResume) {
            raw
        } else {
            resume.candidates.clear()
            resume.candCollectIdx = 0
            val prepared = matrix.occurrences.prepareIntSlotList(variable, matrix)
            resume.candCollectListSize = prepared?.size ?: 0
            matrix.syncCursor(resume.candCollectCursor)
            prepared
        }
        if (list != null) {
            while (resume.candCollectIdx < list.size) {
                if (!work.visit()) return false
                val s = list[resume.candCollectIdx++]
                if (s == premiseSlot || !matrix.isLive(s) ||
                    s in resume.rewritten || s in resume.retained || !resume.seen.add(s)
                ) {
                    continue
                }
                val targetRow = matrix.rowOrNull(s)
                if (targetRow == null ||
                    !isSparsifiableTarget(targetRow, matrix.columns) ||
                    eqRow.size > targetRow.size + 1
                ) {
                    continue
                }
                resume.candidates.add(s)
            }
        }
        resume.candCollectDone = true
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun scanSparsifyCandidates(
        matrix: PresolveMatrix,
        batch: MatrixReadBatch,
        control: ExecutionControl,
        work: Work,
        resume: SparsifyResume,
        premiseSlot: Int,
        eqRow: MatrixRow.LongRow,
        eqMag: Long,
        maxScale: Long,
        sweep: CandidateSweep,
    ): Boolean {
        val scratch = resume.target
        fun replace(slot: Int, replacement: MatrixRow) {
            matrix.replaceRow(
                slot, replacement, foldSingleVar = replacement.size == 0, control = ExecutionControl.Never,
            )
            resume.rewritten.add(slot)
            resume.retained.add(premiseSlot)
            sweep.markChanged()
        }

        // Candidate collection deduplicates targets and excludes the premise. Rewriting one target
        // cannot change the coefficients or numerical semantics read for any other target.
        val workers = batch.workers
        val candidates = resume.candidates
        val pivots = resume.pivots
        while (workers != null && scratch.activeTargetSlot < 0 && resume.candIdx < candidates.size) {
            val start = resume.candIdx
            val end = workers.prefix(start, candidates.size) { i ->
                val size = matrix.rowOrNull(candidates[i])?.size?.toLong() ?: return@prefix Long.MAX_VALUE
                // Magnitude and ratio scans, then at most one full merge per shared term.
                val merge = size + eqRow.size + 2
                saturatedAdd(size * 2, saturatedMul(minOf(size, eqRow.size.toLong()), merge))
            }
            if (end == start) break
            val proposals = arrayOfNulls<MatrixRow>(end - start)
            val complete = batch.analyze(start, end) { _, from, limit, meter ->
                val local = SparsifyTarget()
                val visits = Work(meter)
                for (i in from until limit) {
                    val slot = candidates[i]
                    val row = checkNotNull(batch.integerRow(slot))
                    meter.rows++
                    local.begin(slot, row)
                    proposals[i - start] = batch.processSparsifyTarget(
                        local, pivots, eqRow, eqMag, row, maxScale, visits,
                    )
                    if (visits.stopped) break
                }
            }
            if (!complete) return false
            work.advance(workers.lastWork)
            while (resume.candIdx < end) {
                if (matrix.infeasible || control()) return false
                val slot = candidates[resume.candIdx]
                val replacement = proposals[resume.candIdx - start]
                if (replacement != null) replace(slot, replacement)
                resume.candIdx++
            }
            workers.published()
        }
        resume.candIdx = batch.scan<MatrixRow>(
            resume.candIdx, resume.candidates.size, slotAt = { resume.candidates[it] },
            canStart = { !matrix.infeasible },
            stopped = { work.stopped },
            analyze = { slot ->
                val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow
                if (scratch.activeTargetSlot != slot) {
                    if (slot == premiseSlot || slot in resume.rewritten || slot in resume.retained ||
                        row == null || !isSparsifiableTarget(row, matrix.columns) || eqRow.size > row.size + 1
                    ) return@scan null
                    PresolveMatrix.recordRowVisit(control, 1L)
                    scratch.begin(slot, row)
                }
                val replacement = if (row != null && row === scratch.activeTargetRowRef) {
                    processSparsifyTarget(scratch, resume.pivots, eqRow, eqMag, row, maxScale, work)
                } else {
                    null
                }
                if (!work.stopped) scratch.clear()
                replacement
            },
            commit = ::replace,
        )
        return resume.candIdx == resume.candidates.size
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun MatrixReadBatch.processSparsifyTarget(
        resume: SparsifyTarget,
        pivots: IntLongLookup,
        eqRow: MatrixRow.LongRow,
        eqMag: Long,
        targetLong: MatrixRow.LongRow,
        maxScale: Long,
        work: Work,
    ): MatrixRow? {
        if (!resume.targetMagDone) {
            while (resume.targetMagTermIdx < targetLong.size) {
                if (!work.visit()) return null
                val c = targetLong.coeffs[resume.targetMagTermIdx]
                if (!withinGuard(c)) return null
                resume.targetMagAcc = maxOf(resume.targetMagAcc, abs(c))
                resume.targetMagTermIdx++
            }
            resume.targetMagDone = true
        }
        if (!resume.ratioCountDone) {
            if (!collectSparsifyRatios(targetLong, maxScale, work, resume, pivots)) return null
        }
        while (resume.ratioIdx < resume.orderedScales.size) {
            val rIdx = resume.ratioIdx
            if (!resume.subActive) {
                if (!work.visit()) return null
                resume.beginSubtract()
            }
            val replacement = subtractMatrixEquality(
                targetLong,
                resume.targetMagAcc,
                eqRow,
                eqMag,
                resume.orderedScales[rIdx],
                resume.orderedMultipliers[rIdx],
                maxScale,
                work,
                resume,
            )
            if (work.stopped) return null
            if (replacement != null) return replacement
            resume.clearSubtract()
            resume.ratioIdx = rIdx + 1
        }
        return null
    }

    private fun collectSparsifyRatios(
        target: MatrixRow.LongRow,
        maxScale: Long,
        work: Work,
        resume: SparsifyTarget,
        pivots: IntLongLookup,
    ): Boolean {
        while (resume.ratioTermIdx < target.size) {
            if (!work.visit()) return false
            val term = resume.ratioTermIdx++
            val variable = Term.intVar(target.refs[term])
            val pivot = pivots.getOrDefault(variable, 0L)
            if (pivot == 0L) continue
            val coefficient = target.coeffs[term]
            val divisor = gcdMagnitude(coefficient, pivot).toLong()
            val scale = abs(pivot) / divisor
            if (scale > maxScale) continue
            val multiplier = (coefficient / divisor) * if (pivot < 0L) -1L else 1L
            val key = SparsifyTarget.RatioKey(scale, multiplier)
            resume.ratioCounts[key] = (resume.ratioCounts[key] ?: 0) + 1
        }
        resume.ratioCountDone = true
        resume.orderedScales.clear()
        resume.orderedMultipliers.clear()
        if (resume.ratioCounts.size == 1) {
            val only = resume.ratioCounts.keys.first()
            resume.orderedScales.add(only.scale)
            resume.orderedMultipliers.add(only.multiplier)
        } else if (resume.ratioCounts.size > 1) {
            for (entry in resume.ratioCounts.entries.sortedByDescending { it.value }) {
                resume.orderedScales.add(entry.key.scale)
                resume.orderedMultipliers.add(entry.key.multiplier)
            }
        }
        resume.ratioIdx = 0
        return true
    }

    // --- Helpers ---

    private fun isExactIntMatrixRow(row: MatrixRow?, columns: MatrixColumns): Boolean =
        row != null && row.size > 0 && isAffineFoldableRow(row, columns)

    private fun isSparsifiableTarget(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (!isExactIntMatrixRow(row, columns)) return false
        val longRow = row as MatrixRow.LongRow
        return sidesWithinGuard(longRow, longRow.lower, longRow.upper)
    }

    private fun withinGuard(value: Long): Boolean = value in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD

    // Whether `lower` and `upper` leave headroom on the sides that `row` states.
    private fun sidesWithinGuard(row: MatrixRow.LongRow, lower: Long, upper: Long): Boolean =
        (!(row.hasLower || row.excluded) || withinGuard(lower)) && (!row.hasUpper || withinGuard(upper))

    private fun isSparsifiableEquality(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (!isSparsifiableTarget(row, columns)) return false
        val longRow = row as MatrixRow.LongRow
        return !longRow.excluded && longRow.isPoint
    }

    private fun collectMatrixDefinitions(matrix: PresolveMatrix, work: Work): List<Definition> {
        val out = ArrayList<Definition>()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return emptyList()
            val row = matrix.rowOrNull(slot) ?: continue
            if (!isExactIntMatrixRow(row, matrix.columns)) continue
            val longRow = row as MatrixRow.LongRow
            if (longRow.excluded || !longRow.isPoint || longRow.size < 3) continue
            val p = unitPivotIndex(longRow, work) ?: continue
            val sign = longRow.coeffs[p]
            val definition = try {
                val columns = IntArrayList(longRow.size - 1)
                val coefficients = LongArrayList(longRow.size - 1)
                for (j in 0 until longRow.size) {
                    if (!work.visit()) return emptyList()
                    if (j == p) continue
                    val coeff = longRow.coeffs[j]
                    if (coeff == 0L) continue
                    columns.add(Term.intVar(longRow.refs[j]))
                    coefficients.add(mulExact(-sign, coeff))
                }
                if (columns.size < 2) continue
                // MatrixRow refs are already sorted in ascending intVar order.
                Definition(
                    defSlot = slot,
                    y = Term.intVar(longRow.refs[p]),
                    b = mulExact(sign, longRow.lower),
                    form = SparseLongRow.takeSorted(columns.toIntArray(), coefficients.toLongArray()),
                )
            } catch (_: CheckedLongOverflowException) {
                continue
            }
            out.add(definition)
        }
        return out
    }

    private fun unitPivotIndex(row: MatrixRow.LongRow, work: Work): Int? {
        var best = -1
        for (j in 0 until row.size) {
            if (!work.visit()) return null
            if (row.coeffs[j] != 1L && row.coeffs[j] != -1L) continue
            if (best < 0 || Term.intVar(row.refs[j]) < Term.intVar(row.refs[best])) best = j
        }
        return if (best < 0) null else best
    }

    private fun rarestPartnerVar(
        def: Definition,
        occ: com.eignex.klause.presolve.MatrixOccurrenceIndex,
        work: Work,
    ): Int? {
        var bestVar = -1
        var bestDeg = Int.MAX_VALUE
        for (position in 0 until def.form.size) {
            if (!work.visit()) return null
            val v = def.form.columnAt(position)
            val deg = occ.intDegree(v)
            if (deg == 0) return null
            if (deg < bestDeg) {
                bestDeg = deg
                bestVar = v
            }
        }
        return if (bestVar < 0) null else bestVar
    }

    private fun matchMatrixMultiplier(row: MatrixRow.LongRow, def: Definition, work: Work): Long? {
        if (row.size < def.form.size) return null
        var k = 0L
        var ri = 0
        for (position in 0 until def.form.size) {
            if (!work.visit()) return null
            val x = def.form.columnAt(position)
            val a = def.form.coefficientAt(position)
            while (ri < row.size && Term.intVar(row.refs[ri]) < x) {
                if (!work.visit()) return null
                ri++
            }
            if (ri == row.size || Term.intVar(row.refs[ri]) != x) return null
            val c = row.coeffs[ri]
            if (a == 0L || (c == Long.MIN_VALUE && a == -1L) || c % a != 0L) return null
            val ratio = c / a
            if (ratio == 0L) return null
            if (k == 0L) {
                k = ratio
            } else if (k != ratio) {
                return null
            }
        }
        return if (k == 0L) null else k
    }

    private fun rewriteMatrixRow(
        row: MatrixRow.LongRow,
        def: Definition,
        k: Long,
        columns: MatrixColumns,
        work: Work,
    ): MatrixRow? = try {
        val shift = mulExact(k, def.b)
        if (!withinGuard(shift) || !sidesWithinGuard(row, row.lower, row.upper) ||
            columns.coeffEquilibrationAdmitsIntegerSlack(k)
        ) {
            null
        } else {
            val refs = IntArrayList(row.size)
            val coeffs = LongArrayList(row.size)
            var partner = 0
            for (j in 0 until row.size) {
                if (!work.visit()) return null
                val variable = Term.intVar(row.refs[j])
                if (partner < def.form.size && def.form.columnAt(partner) == variable) {
                    partner++
                    continue
                }
                if (variable == def.y) {
                    val merged = addExact(row.coeffs[j], k)
                    if (columns.coeffEquilibrationAdmitsIntegerSlack(merged)) return null
                }
                refs.add(row.refs[j])
                coeffs.add(row.coeffs[j])
            }
            refs.add(Term.ofIntVar(def.y))
            coeffs.add(k)
            val nextLo = if (row.hasLower || row.excluded) addExact(row.lower, shift) else 0L
            val nextHi = if (row.hasUpper) addExact(row.upper, shift) else 0L
            row.withTerms(refs.toIntArray(), coeffs.toLongArray(), nextLo, nextHi, row.activator)
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun MatrixReadBatch.subtractMatrixEquality(
        target: MatrixRow.LongRow,
        targetMag: Long,
        equality: MatrixRow.LongRow,
        equalityMag: Long,
        scale: Long,
        multiplier: Long,
        maxScale: Long,
        work: Work,
        resume: SparsifyTarget,
    ): MatrixRow? = try {
        val growthLimit = minOf(SUB_SUM_OVERFLOW_GUARD, maxScale * maxOf(targetMag, equalityMag))
        val outRefs = resume.subOutRefs
        val outCoeffs = resume.subOutCoeffs
        while (resume.subI < target.size || resume.subJ < equality.size) {
            if (!work.visit()) return null
            val i = resume.subI
            val j = resume.subJ
            val ref: Int
            val coeff: Long
            val isFillIn: Boolean
            when {
                j >= equality.size || (
                    i < target.size &&
                        MatrixRow.canonicalOrderKey(target.refs[i]) < MatrixRow.canonicalOrderKey(equality.refs[j])
                    ) -> {
                    ref = target.refs[i]
                    coeff = mulExact(scale, target.coeffs[i])
                    isFillIn = false
                    resume.subI = i + 1
                }
                i >= target.size ||
                    MatrixRow.canonicalOrderKey(equality.refs[j]) < MatrixRow.canonicalOrderKey(target.refs[i]) -> {
                    ref = equality.refs[j]
                    coeff = subExact(0L, mulExact(multiplier, equality.coeffs[j]))
                    isFillIn = true
                    resume.subJ = j + 1
                }
                else -> {
                    ref = target.refs[i]
                    coeff = subExact(mulExact(scale, target.coeffs[i]), mulExact(multiplier, equality.coeffs[j]))
                    isFillIn = false
                    resume.subI = i + 1
                    resume.subJ = j + 1
                }
            }
            if (coeff != 0L) {
                if (isFillIn) resume.subFillIn++
                if (coeff !in -growthLimit..growthLimit || admitsIntegerSlack(coeff)) {
                    return null
                }
                outRefs.add(ref)
                outCoeffs.add(coeff)
            }
        }
        // Avoid introducing dependencies on new columns except when the replacement
        // is unary and can immediately restrict that column. The equality remains live.
        if (outRefs.size >= target.size || (resume.subFillIn > 0 && outRefs.size > 1)) {
            null
        } else {
            val eqBound = equality.lower
            val nextLo = if (target.hasLower || target.excluded) {
                subExact(mulExact(scale, target.lower), mulExact(multiplier, eqBound))
            } else {
                0L
            }
            val nextHi = if (target.hasUpper) {
                subExact(mulExact(scale, target.upper), mulExact(multiplier, eqBound))
            } else {
                0L
            }
            if (!sidesWithinGuard(target, nextLo, nextHi) || !work.visit()) {
                null
            } else {
                target.withTerms(outRefs.toIntArray(), outCoeffs.toLongArray(), nextLo, nextHi, target.activator)
            }
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }
}
