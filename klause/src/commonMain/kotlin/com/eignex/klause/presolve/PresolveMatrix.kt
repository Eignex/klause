package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd

// Undo journal capturing mutations during an active PresolveMatrix transaction so interrupted edits roll back cleanly.
internal class MatrixUndoJournal(
    val savedSlotCount: Int,
    val savedLiveSlotCount: Int,
    val savedLiveRowCount: Int,
    val savedLiveNonLinearCount: Int,
    val savedLiveClauseCount: Int,
    val savedLiveTermCount: Long,
    val savedLiveClauseTermCount: Long,
    val savedModified: Boolean,
    val savedMatrixInfeasible: Boolean,
    val savedObjective: LinearObjective?,
    val savedObjectiveOffset: Double,
    val savedRebuildSize: Int,
    val savedLogHead: MatrixChangeCursor,
    val savedColumnsInfeasible: Boolean,
    val savedNumBoolVars: Int,
    val savedBoolColumnsModified: Boolean,
) {
    sealed interface Entry {
        class BoolCol(
            val v: Int,
            val state: Byte,
            val wasInitial: Boolean,
            val newBoolPinCount: Int,
            val modified: Boolean,
            val infeasible: Boolean,
        ) : Entry

        class IntCol(
            val v: Int,
            val lo: Long,
            val hi: Long,
            val openLo: Boolean,
            val openHi: Boolean,
            val domain: IntDomain?,
            val modified: Boolean,
            val widened: Boolean,
            val infeasible: Boolean,
        ) : Entry

        class RealCol(
            val r: Int,
            val lo: Double,
            val hi: Double,
            val modified: Boolean,
            val infeasible: Boolean,
        ) : Entry

        class AddedSlot(val slot: Int, val row: MatrixRow?, val factor: Factor?) : Entry

        class TombstonedSlot(
            val slot: Int,
            val row: MatrixRow?,
            val factor: Factor?,
            val origin: Factor?,
        ) : Entry

        class ReplacedRow(
            val slot: Int,
            val oldRow: MatrixRow,
            val newRow: MatrixRow,
            val oldOrigin: Factor?,
        ) : Entry

        class ReplacedFactor(
            val slot: Int,
            val oldFactor: Factor,
            val newFactor: Factor,
        ) : Entry

        class BoolPinFlags(
            val v: Int,
            val consumed: Boolean,
            val eliminated: Boolean,
        ) : Entry
    }

    val entries = ArrayList<Entry>()
}

// Session-owned mutable presolve matrix holding column state across Bool, Int and Real namespaces,
// a stable monotonic slot table of canonical MatrixRows and non-linear Factors, a single shared
// occurrence index, append-only change logs with per-pass cursors, the active LinearObjective,
// and the SourceRebuilds stack.
internal class PresolveMatrix internal constructor(
    val source: Problem,
    val columns: MatrixColumns,
    initialObjective: LinearObjective? = null,
    val tuning: PresolveTuning = PresolveTuning.DEFAULT,
) {
    val numBoolVars: Int get() = columns.numBoolVars
    val numIntVars: Int get() = columns.numIntVars
    val numRealVars: Int get() = columns.numRealVars

    val occurrences = MatrixOccurrenceIndex(
        numBoolVars,
        numIntVars,
        numRealVars,
        eagerRemoveLimit = tuning.occurrenceEagerRemoveLimit,
        compactRatio = tuning.occurrenceCompactRatio,
    )
    internal val changeLog = MatrixChangeLog(numBoolVars, numIntVars, numRealVars)

    private val rows = MatrixPages<MatrixRow>()
    private val factors = MatrixPages<Factor>()
    private val origins = MatrixPages<Factor>()
    private val sourceFactorIds = IntArrayList()
    private val tombstones = DynamicBits()
    private val impliedFlags = DynamicBits()

    private val rebuildStack = ArrayList<SourceRebuilds>()

    var objective: LinearObjective? = initialObjective
        private set

    var objectiveOffset: Double = 0.0
        private set

    val slotCount: Int get() = rows.size

    var liveSlotCount: Int = 0
        private set

    var liveRowCount: Int = 0
        private set

    var liveNonLinearCount: Int = 0
        private set

    var liveClauseCount: Int = 0
        private set

    val isClausal: Boolean
        get() = numIntVars == 0 && numRealVars == 0 && numBoolVars > 0 &&
            liveRowCount == 0 && liveClauseCount > 0 && liveClauseCount == liveNonLinearCount

    var liveTermCount: Long = 0L
        private set

    var liveClauseTermCount: Long = 0L
        private set

    var modified: Boolean = false
        private set

    private var matrixInfeasible: Boolean = false

    val infeasible: Boolean get() = matrixInfeasible || columns.infeasible

    private var activeTransaction: MatrixUndoJournal? = null

    val inTransaction: Boolean get() = activeTransaction != null

    // Called by the writer before publishing the version. Readers fork without writing to it.
    fun freeze() {
        check(!inTransaction)
        rows.freeze()
        factors.freeze()
        origins.freeze()
        occurrences.freeze()
        clauseEdits = null
    }

    var clauseEdits: MutableList<ClauseEdit>? = null

    fun snapshotWork(): Long = slotCount.toLong() + 3L * (slotCount / MatrixPages.WIDTH + 1) +
        numBoolVars * 4L + numIntVars * 6L + numRealVars * 5L +
        changeLog.entries() + rebuildStack.size + occurrences.boolDropLogSize

    fun fork(token: ExecutionControl): PresolveMatrix? {
        check(!inTransaction)
        val work = snapshotWork()
        if (token() || !token.fitsPresolveEntry(work)) return null
        token.charge(work)
        val dest = PresolveMatrix(source, columns.fork(), objective, tuning)
        occurrences.copyInto(dest.occurrences)
        rows.copyInto(dest.rows)
        factors.copyInto(dest.factors)
        origins.copyInto(dest.origins)
        dest.sourceFactorIds.addAll(sourceFactorIds)
        dest.tombstones.resize(tombstones.size)
        dest.impliedFlags.resize(impliedFlags.size)
        tombstones.forEachSet { dest.tombstones.set(it) }
        impliedFlags.forEachSet { dest.impliedFlags.set(it) }
        dest.rebuildStack.addAll(rebuildStack)
        dest.liveSlotCount = liveSlotCount
        dest.liveRowCount = liveRowCount
        dest.liveNonLinearCount = liveNonLinearCount
        dest.liveClauseCount = liveClauseCount
        dest.liveTermCount = liveTermCount
        dest.liveClauseTermCount = liveClauseTermCount
        dest.modified = modified
        dest.objectiveOffset = objectiveOffset
        dest.matrixInfeasible = matrixInfeasible
        changeLog.copyInto(dest.changeLog)
        return dest.takeUnless { token() }
    }

    internal fun markModified() {
        modified = true
    }

    // The real bounds in force, which are the source's own arrays while no pass has moved one.
    fun currentRealLower(): DoubleArray = if (columns.realColumnsModified) columns.copyRealLower() else source.realLower

    fun currentRealUpper(): DoubleArray = if (columns.realColumnsModified) columns.copyRealUpper() else source.realUpper

    fun markInfeasible() {
        matrixInfeasible = true
        modified = true
    }

    fun setObjective(next: LinearObjective?) {
        if (objective === next) return
        objective = next
        modified = true
    }

    fun addObjectiveOffset(delta: Double) {
        if (delta == 0.0) return
        objectiveOffset += delta
        modified = true
    }

    fun hasNewRebuildSince(input: PresolveMatrix): Boolean = rebuildStack.size > input.rebuildStack.size

    fun pushRebuild(rebuilds: SourceRebuilds) {
        if (rebuilds.isEmpty) return
        for (step in rebuilds.steps) {
            when (step) {
                is RebuildStep.SatisfyClauses -> markBoolEliminated(step.variable)
                is RebuildStep.CopyLiteral -> markBoolEliminated(step.variable)
                is RebuildStep.ComparisonValue -> markBoolEliminated(step.variable)
                is RebuildStep.RepairClause -> if (step.clause.size == 1) markBoolEliminated(Lit.variable(step.literal))
                is RebuildStep.RealAffineValue -> columns.markRealEliminated(step.variable)
                else -> Unit
            }
        }
        rebuildStack.add(rebuilds)
        modified = true
    }

    fun markInitialBoolPinConsumed(v: Int) {
        columns.markInitialBoolPinConsumed(v, activeTransaction)
    }

    fun markBoolEliminated(v: Int) {
        columns.markBoolEliminated(v, activeTransaction)
    }

    private fun markRowInitialBoolPinsConsumed(row: MatrixRow) {
        if (!row.isUnconditional) columns.markInitialBoolPinConsumed(row.activator, activeTransaction)
        val refs = row.refs
        for (k in 0 until row.size) {
            val ref = refs[k]
            if (Term.isBool(ref)) {
                columns.markInitialBoolPinConsumed(Lit.variable(Term.lit(ref)), activeTransaction)
            }
        }
    }

    private fun markFactorInitialBoolPinsConsumed(factor: Factor) {
        for (v in factor.boolVars) columns.markInitialBoolPinConsumed(v, activeTransaction)
    }

    fun composedRebuilds(): SourceRebuilds =
        if (rebuildStack.isEmpty()) SourceRebuilds.NONE else SourceRebuilds.compose(rebuildStack)

    fun isLive(slot: Int): Boolean = slot in 0 until slotCount && !tombstones[slot]

    fun isRow(slot: Int): Boolean = isLive(slot) && rows[slot] != null

    fun isNonLinear(slot: Int): Boolean = isLive(slot) && factors[slot] != null

    fun isIndicatorSlot(slot: Int): Boolean {
        val factor = factorOrNull(slot) ?: return false
        return factor is Linear && factor.isImplied
    }

    fun isImplied(slot: Int): Boolean = slot in 0 until slotCount && impliedFlags[slot]

    fun rowOrNull(slot: Int): MatrixRow? = if (isLive(slot)) rows[slot] else null

    fun factorOrNull(slot: Int): Factor? = if (isLive(slot)) factors[slot] else null

    internal fun originOrNull(slot: Int): Factor? = if (isLive(slot)) origins[slot] else null

    internal fun sourceFactorId(slot: Int): Int =
        if (slot in 0 until sourceFactorIds.size) sourceFactorIds[slot] else -1

    // Reads a live MatrixRow while charging work and recording a row visit on the active PresolveInvocation.
    fun readRow(slot: Int, control: ExecutionControl = ExecutionControl.Never): MatrixRow? {
        val row = rowOrNull(slot) ?: return null
        chargeRowRead(row, control)
        return row
    }

    internal fun chargeRowRead(row: MatrixRow, control: ExecutionControl) {
        control.charge(1L + row.size)
        recordRowVisit(control, 1L)
    }

    internal fun slotMentionsBool(slot: Int, v: Int): Boolean {
        if (!isLive(slot)) return false
        rows[slot]?.let { return it.containsBool(v) }
        val f = factors[slot] ?: return false
        return v in f.boolVars
    }

    internal fun slotMentionsInt(slot: Int, v: Int): Boolean {
        if (!isLive(slot)) return false
        rows[slot]?.let { return it.containsInt(v) }
        val f = factors[slot] ?: return false
        return v in f.intVars
    }

    internal fun slotMentionsReal(slot: Int, r: Int): Boolean {
        if (!isLive(slot)) return false
        rows[slot]?.let { return it.containsReal(r) }
        val f = factors[slot] ?: return false
        return r in f.variables.reals
    }

    fun pinBool(v: Int, value: Boolean, control: ExecutionControl = ExecutionControl.Never): Boolean {
        control.charge(1L)
        if (!columns.pinBool(v, value, activeTransaction)) return false
        changeLog.recordBoolCol(v)
        modified = true
        return true
    }

    // Substitution must fund the retained columns copied by the state and occurrence arrays as well as the new tail.
    fun tryAppendBoolColumns(count: Int, control: ExecutionControl): Boolean {
        if (count == 0) return true
        val work = numBoolVars.toLong() + count
        if (!control.fitsPresolveWork(work) || control.presolveStoppedImmediately()) return false
        control.charge(numBoolVars.toLong())
        appendBoolColumns(count, control)
        return true
    }

    fun appendBoolColumns(count: Int, control: ExecutionControl = ExecutionControl.Never): Int {
        require(count >= 0) { "count must be non-negative: $count" }
        if (count == 0) return numBoolVars
        control.charge(count.toLong())
        val start = columns.appendBoolColumns(count)
        occurrences.growBoolVars(columns.numBoolVars)
        changeLog.growBoolVars(columns.numBoolVars)
        modified = true
        return start
    }

    fun addBoolColumn(control: ExecutionControl = ExecutionControl.Never): Int = appendBoolColumns(1, control)

    private inline fun editIntColumn(v: Int, control: ExecutionControl, edit: () -> Boolean): Boolean {
        control.charge(1L)
        if (!edit()) return false
        changeLog.recordIntCol(v)
        modified = true
        return true
    }

    private inline fun editRealColumn(r: Int, control: ExecutionControl, edit: () -> Boolean): Boolean {
        control.charge(1L)
        if (!edit()) return false
        changeLog.recordRealCol(r)
        modified = true
        return true
    }

    private inline fun recordExclusion(
        v: Int,
        control: ExecutionControl,
        exclude: () -> IntExcludeResult,
    ): IntExcludeResult {
        control.charge(1L)
        val result = exclude()
        if (result == IntExcludeResult.EXCLUDED || result == IntExcludeResult.INFEASIBLE) {
            changeLog.recordIntCol(v)
            modified = true
        }
        return result
    }

    fun tightenIntLower(v: Int, newLower: Long, control: ExecutionControl = ExecutionControl.Never): Boolean =
        editIntColumn(v, control) { columns.tightenIntLower(v, newLower, activeTransaction) }

    fun tightenIntUpper(v: Int, newUpper: Long, control: ExecutionControl = ExecutionControl.Never): Boolean =
        editIntColumn(v, control) { columns.tightenIntUpper(v, newUpper, activeTransaction) }

    fun excludeIntValue(v: Int, value: Long, control: ExecutionControl = ExecutionControl.Never): IntExcludeResult =
        recordExclusion(v, control) { columns.excludeIntValue(v, value, activeTransaction) }

    fun excludeIntValues(
        v: Int,
        values: LongArray,
        control: ExecutionControl = ExecutionControl.Never,
    ): IntExcludeResult =
        recordExclusion(v, control) { columns.excludeIntValues(v, values, activeTransaction) }

    fun restrictIntDomain(
        v: Int,
        domain: IntDomain,
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean = editIntColumn(v, control) { columns.restrictIntDomain(v, domain, activeTransaction) }

    fun widenIntColumn(
        v: Int,
        newLower: Long,
        newUpper: Long,
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean = editIntColumn(v, control) { columns.widenIntDomain(v, newLower, newUpper, activeTransaction) }

    fun tightenRealLower(r: Int, newLower: Double, control: ExecutionControl = ExecutionControl.Never): Boolean =
        editRealColumn(r, control) { columns.tightenRealLower(r, newLower, activeTransaction) }

    fun tightenRealUpper(r: Int, newUpper: Double, control: ExecutionControl = ExecutionControl.Never): Boolean =
        editRealColumn(r, control) { columns.tightenRealUpper(r, newUpper, activeTransaction) }

    // Adds a MatrixRow, folding unconditional 0/1-var rows directly into column bounds when foldSingleVar is true.
    // Returns the allocated slot id, or -1 if the row was folded/tombstoned immediately.
    fun addRow(
        row: MatrixRow,
        implied: Boolean = false,
        origin: Factor? = null,
        foldSingleVar: Boolean = true,
        markAsModified: Boolean = true,
        control: ExecutionControl = ExecutionControl.Never,
        sourceFactorId: Int = -1,
    ): Int {
        control.charge(1L + row.size)
        var toStore = row
        var rowOrigin = origin
        if (foldSingleVar && row.isFoldable) {
            when (val folded = foldIntoColumns(row)) {
                is RowFoldResult.Tombstone -> {
                    modified = true
                    return -1
                }
                is RowFoldResult.Retain -> {
                    if (folded.row !== row) {
                        toStore = folded.row
                        rowOrigin = null
                        modified = true
                    }
                }
            }
        }
        val slot = rows.size
        rows.add(toStore)
        factors.add(null)
        origins.add(rowOrigin)
        sourceFactorIds.add(sourceFactorId)
        tombstones.add(false)
        impliedFlags.add(implied)
        occurrences.indexRow(slot, toStore)
        liveSlotCount++
        liveRowCount++
        liveTermCount += toStore.size.toLong()
        changeLog.recordSlot(slot)
        activeTransaction?.entries?.add(MatrixUndoJournal.Entry.AddedSlot(slot, toStore, null))
        if (markAsModified) modified = true
        return slot
    }

    fun addFactor(
        factor: Factor,
        implied: Boolean = false,
        markAsModified: Boolean = true,
        control: ExecutionControl = ExecutionControl.Never,
        sourceFactorId: Int = -1,
    ): Int {
        val slot = rows.size
        rows.add(null)
        factors.add(factor)
        origins.add(null)
        sourceFactorIds.add(sourceFactorId)
        tombstones.add(false)
        impliedFlags.add(implied)
        val indexedVars = occurrences.indexFactor(slot, factor)
        control.charge(1L + indexedVars)
        liveSlotCount++
        liveNonLinearCount++
        liveTermCount += indexedVars.toLong()
        if (factor is Clause) {
            liveClauseCount++
            liveClauseTermCount += indexedVars.toLong()
        }
        changeLog.recordSlot(slot)
        activeTransaction?.entries?.add(MatrixUndoJournal.Entry.AddedSlot(slot, null, factor))
        if (markAsModified) modified = true
        return slot
    }

    // Replaces a live MatrixRow in place, folding if shortened to 0/1 vars. Returns true if the slot remains live.
    fun replaceRow(
        slot: Int,
        newRow: MatrixRow,
        foldSingleVar: Boolean = true,
        control: ExecutionControl = ExecutionControl.Never,
        origin: Factor? = null,
    ): Boolean {
        val oldRow = rowOrNull(slot) ?: return false
        control.charge(1L + newRow.size)
        markRowInitialBoolPinsConsumed(oldRow)
        var toStore = newRow
        var nextOrigin = origin
        if (foldSingleVar && newRow.isFoldable) {
            when (val folded = foldIntoColumns(newRow)) {
                is RowFoldResult.Tombstone -> {
                    tombstone(slot, control)
                    return false
                }
                is RowFoldResult.Retain -> {
                    if (folded.row !== newRow) nextOrigin = null
                    toStore = folded.row
                }
            }
        }
        val oldOrigin = origins[slot]
        activeTransaction?.entries?.add(MatrixUndoJournal.Entry.ReplacedRow(slot, oldRow, toStore, oldOrigin))
        occurrences.updateRow(slot, oldRow, toStore)
        rows[slot] = toStore
        origins[slot] = nextOrigin
        liveTermCount += (toStore.size - oldRow.size).toLong()
        changeLog.recordSlot(slot)
        modified = true
        return true
    }

    // Replaces a live non-linear Factor in place, updating the shared occurrence index and change log.
    fun replaceFactor(
        slot: Int,
        newFactor: Factor,
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        val oldFactor = factorOrNull(slot) ?: return false
        if (oldFactor === newFactor) return true
        markFactorInitialBoolPinsConsumed(oldFactor)
        activeTransaction?.entries?.add(MatrixUndoJournal.Entry.ReplacedFactor(slot, oldFactor, newFactor))
        val delta = occurrences.updateFactor(slot, oldFactor, newFactor)
        factors[slot] = newFactor
        liveTermCount += delta.toLong()
        if (oldFactor is Clause) {
            liveClauseCount--
            liveClauseTermCount -= oldFactor.boolVars.size.toLong()
        }
        if (newFactor is Clause) {
            liveClauseCount++
            liveClauseTermCount += newFactor.boolVars.size.toLong()
        }
        control.charge(1L + oldFactor.intVars.size + newFactor.intVars.size)
        changeLog.recordSlot(slot)
        modified = true
        return true
    }

    fun tombstone(slot: Int, control: ExecutionControl = ExecutionControl.Never) {
        if (!isLive(slot)) return
        val row = rows[slot]
        val factor = factors[slot]
        val origin = origins[slot]
        activeTransaction?.entries?.add(MatrixUndoJournal.Entry.TombstonedSlot(slot, row, factor, origin))
        tombstones.set(slot)
        rows[slot] = null
        factors[slot] = null
        origins[slot] = null
        liveSlotCount--
        if (row != null) {
            markRowInitialBoolPinsConsumed(row)
            control.charge(1L + row.size)
            occurrences.unindexRow(row)
            liveRowCount--
            liveTermCount -= row.size.toLong()
        } else if (factor != null) {
            markFactorInitialBoolPinsConsumed(factor)
            val weight = occurrences.unindexFactor(factor)
            control.charge(1L + weight)
            liveNonLinearCount--
            liveTermCount -= weight.toLong()
            if (factor is Clause) {
                liveClauseCount--
                liveClauseTermCount -= weight.toLong()
            }
        }
        changeLog.recordSlot(slot)
        modified = true
    }

    private fun foldIntoColumns(row: MatrixRow): RowFoldResult {
        val folded = row.foldUnconditional(columns, activeTransaction)
        if (folded.changedBool >= 0) changeLog.recordBoolCol(folded.changedBool)
        if (folded.changedInt >= 0) changeLog.recordIntCol(folded.changedInt)
        if (folded.changedReal >= 0) changeLog.recordRealCol(folded.changedReal)
        return folded
    }

    // Folds a 0/1-variable unconditional row in place, updating column bounds and changeLog consistently.
    // Returns true if the slot was modified or tombstoned.
    fun foldSlot(slot: Int, control: ExecutionControl = ExecutionControl.Never): Boolean {
        val row = rowOrNull(slot) ?: return false
        if (!row.isFoldable) return false
        control.charge(1L + row.size)
        val folded = foldIntoColumns(row)
        when {
            folded !is RowFoldResult.Retain -> tombstone(slot, control)
            folded.row !== row -> replaceRow(slot, folded.row, foldSingleVar = false, control = control)
            folded.changesColumn -> modified = true
            else -> return false
        }
        return true
    }

    // Substitutes fixed columns into a single live slot (or specializes an implied Linear).
    // Returns true if the slot was modified or tombstoned.
    fun substituteFixedInSlot(slot: Int, control: ExecutionControl = ExecutionControl.Never): Boolean {
        if (!isLive(slot)) return false
        val row = rows[slot]
        if (row != null) {
            chargeRowRead(row, control)
            val reduced = row.substituteFixed(columns)
            if (reduced === row) return false
            replaceRow(slot, reduced, foldSingleVar = true, control = control)
            return true
        }
        val factor = factors[slot] ?: return false
        return specializeIndicatorSlot(slot, factor, control)
    }

    private fun specializeIndicatorSlot(slot: Int, factor: Factor, control: ExecutionControl): Boolean {
        if (factor !is Linear || !factor.isImplied) return false
        control.charge(1L)
        val lit = factor.activatorLit
        val pinned = columns.boolValueOrNull(Lit.variable(lit)) ?: return false
        val wasImplied = isImplied(slot)
        val sourceId = sourceFactorId(slot)
        if (pinned == Lit.isPositive(lit)) {
            val exactRow = !columns.semantics.relaxesRows(factor.realVars.size)
            val row = PresolveMatrixCodec.rowFromLinearUnconditionalOrNull(factor, exact = exactRow) ?: return false
            tombstone(slot, control)
            addRow(
                row,
                implied = wasImplied,
                control = control,
                sourceFactorId = sourceId,
            )
        } else {
            tombstone(slot, control)
        }
        return true
    }

    // Cascades fixed-column substitution and 0/1-variable bound folding until fixpoint or cancellation.
    // Returns true if completed without cancellation, false if cooperatively stopped.
    fun propagateFixedColumns(control: ExecutionControl = ExecutionControl.Never): Boolean {
        PresolveScan(control).use { scan ->
            val boolQueue = IntArrayList(0)
            val intQueue = IntArrayList(0)
            val realQueue = IntArrayList(0)
            val queuedBool = Bits(numBoolVars)
            val queuedInt = Bits(numIntVars)
            val queuedReal = Bits(numRealVars)

            fun enqueueBool(v: Int) {
                if (!queuedBool[v] && columns.isBoolPinned(v) && occurrences.boolDegree(v) > 0) {
                    queuedBool.set(v)
                    boolQueue.add(v)
                }
            }

            fun enqueueInt(v: Int) {
                if (!queuedInt[v] && occurrences.intDegree(v) > 0 && columns.isIntFixed(v)) {
                    queuedInt.set(v)
                    intQueue.add(v)
                }
            }

            fun enqueueReal(r: Int) {
                if (!queuedReal[r] && columns.isRealFixed(r) && occurrences.realDegree(r) > 0) {
                    queuedReal.set(r)
                    realQueue.add(r)
                }
            }

            for (v in 0 until numBoolVars) enqueueBool(v)
            for (v in 0 until numIntVars) enqueueInt(v)
            for (r in 0 until numRealVars) enqueueReal(r)

            val colWatch = syncedCursor()

            fun harvestNewlyFixed(): Boolean {
                for (b in drainChangedBoolCols(colWatch, scan) ?: return false) {
                    queuedBool.clear(b)
                    enqueueBool(b)
                }
                for (v in drainChangedIntCols(colWatch, scan) ?: return false) {
                    queuedInt.clear(v)
                    enqueueInt(v)
                }
                for (r in drainChangedRealCols(colWatch, scan) ?: return false) {
                    queuedReal.clear(r)
                    enqueueReal(r)
                }
                return true
            }

            var bi = 0
            var ii = 0
            var ri = 0
            while (!infeasible && (bi < boolQueue.size || ii < intQueue.size || ri < realQueue.size)) {
                if (scan.poll()) return false
                val slots = when {
                    bi < boolQueue.size -> occurrences.liveBoolSlots(boolQueue[bi++], this, scan)
                    ii < intQueue.size -> occurrences.liveIntSlots(intQueue[ii++], this, scan)
                    else -> occurrences.liveRealSlots(realQueue[ri++], this, scan)
                }
                for (slot in slots) {
                    if (scan.poll()) return false
                    if (infeasible) break
                    if (substituteFixedInSlot(slot, scan) && !harvestNewlyFixed()) return false
                }
            }
            return true
        }
    }

    // Folds all remaining unconditional 0- and 1-variable linear rows into column bounds,
    // cascading any newly fixed columns so no unconditional single-variable linear row survives.
    fun foldAllSingleVarRows(control: ExecutionControl = ExecutionControl.Never): Boolean {
        if (infeasible) return false
        var changed = false
        PresolveScan(control).use { scan ->
            for (slot in 0 until slotCount) {
                if (infeasible || scan.poll()) break
                if (foldSlot(slot, scan)) changed = true
            }
            if (changed && !infeasible && !scan.poll()) {
                propagateFixedColumns(scan)
            }
        }
        return changed
    }

    fun newCursor(): MatrixChangeCursor = MatrixChangeCursor()

    // A cursor for which only later changes are pending.
    fun syncedCursor(): MatrixChangeCursor = newCursor().also { syncCursor(it) }

    fun syncCursor(cursor: MatrixChangeCursor) {
        changeLog.syncToHead(cursor)
    }

    // Whether a pass has nothing to do: its input is empty, or unchanged since `cursor`. An empty input counts as seen.
    fun idleSince(
        cursor: MatrixChangeCursor,
        empty: Boolean,
        bools: Boolean = false,
        ints: Boolean = false,
        reals: Boolean = false,
    ): Boolean {
        if (empty) syncCursor(cursor)
        return empty || changeLog.unchangedSince(cursor, bools, ints, reals)
    }

    // The result of a pass that has nothing to do or no budget to do it with, null when the pass should run. A pass
    // that is `resuming` an interrupted slice has work left even on an unchanged matrix.
    fun resultWithoutPass(
        cursor: MatrixChangeCursor,
        control: ExecutionControl,
        empty: Boolean = false,
        bools: Boolean = false,
        ints: Boolean = false,
        reals: Boolean = false,
        resuming: Boolean = false,
    ): MatrixPassResult? = when {
        infeasible -> MatrixPassResult(changed = false, infeasible = true)
        !resuming && idleSince(cursor, empty, bools, ints, reals) -> MatrixPassResult.UNCHANGED
        control() -> MatrixPassResult.INTERRUPTED
        else -> null
    }

    // Null means the batch is still private to the cursor. An empty array acknowledges a complete drain.
    fun drainChangedSlots(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        changeLog.drainSlots(cursor, this, control, includeRemoved = false)

    fun drainChangedSlotIds(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        changeLog.drainSlots(cursor, this, control, includeRemoved = true)

    fun drainChangedBoolCols(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        changeLog.drainBoolCols(cursor, control)

    fun drainChangedIntCols(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        changeLog.drainIntCols(cursor, control)

    fun drainChangedRealCols(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        changeLog.drainRealCols(cursor, control)

    fun drainChangedSlots(cursor: MatrixChangeCursor): IntArray =
        checkNotNull(drainChangedSlots(cursor, ExecutionControl.Never))

    fun drainChangedBoolCols(cursor: MatrixChangeCursor): IntArray =
        checkNotNull(drainChangedBoolCols(cursor, ExecutionControl.Never))

    fun drainChangedIntCols(cursor: MatrixChangeCursor): IntArray =
        checkNotNull(drainChangedIntCols(cursor, ExecutionControl.Never))

    fun drainChangedRealCols(cursor: MatrixChangeCursor): IntArray =
        checkNotNull(drainChangedRealCols(cursor, ExecutionControl.Never))

    fun liveBoolSlots(v: Int, control: ExecutionControl = ExecutionControl.Never): IntArray =
        occurrences.liveBoolSlots(v, this, control)

    fun liveIntSlots(v: Int, control: ExecutionControl = ExecutionControl.Never): IntArray =
        occurrences.liveIntSlots(v, this, control)

    fun liveRealSlots(r: Int, control: ExecutionControl = ExecutionControl.Never): IntArray =
        occurrences.liveRealSlots(r, this, control)

    // Visits every live unconditional equality MatrixRow and implied LinearRow equality on this matrix.
    // Returns false when a callback stops early or `scan.poll()` triggers.
    @Suppress("LongParameterList")
    internal inline fun forEachUnconditionalEquality(
        scan: PresolveScan,
        skipSlots: Bits? = null,
        rowFilter: (MatrixRow) -> Boolean = { true },
        onSlot: () -> Unit = {},
        onRow: (slot: Int, row: MatrixRow) -> Boolean,
        onImplied: (row: LinearRow) -> Boolean,
    ): Boolean {
        for (slot in 0 until slotCount) {
            if (!isLive(slot) || (skipSlots != null && skipSlots[slot])) continue
            if (scan.poll()) return false
            onSlot()
            val row = rowOrNull(slot)
            if (row != null) {
                if (rowFilter(row) && !onRow(slot, row)) return false
            } else {
                val factor = factorOrNull(slot) ?: continue
                for (declared in factor.impliedLinearRows) {
                    if (scan.poll()) return false
                    if (declared.relation == LinearOp.EQ &&
                        declared.activator == LinearRow.ALWAYS &&
                        !declared.strict &&
                        !onImplied(declared)
                    ) {
                        return false
                    }
                }
            }
        }
        return true
    }

    // Materializes this matrix into a BakedProblem over [base]'s columns, using dirty-component baking
    // when eligible and falling back to whole-model baking otherwise.
    @Suppress("LongParameterList")
    internal fun materializeBaked(
        base: BakedProblem,
        budget: PresolveBudget? = null,
        control: ExecutionControl = ExecutionControl.Never,
        refuted: Boolean = infeasible,
        reuseBaseRootFixpoint: Boolean = false,
        keepProbingEligible: Boolean = false,
        admitMaterialization: Boolean = false,
        observation: PresolveInvocation? = null,
    ): BakedProblem = ComponentRootBake.materializeMatrix(
        matrix = this,
        base = base,
        budget = budget,
        control = control,
        refuted = refuted,
        reuseBaseRootFixpoint = reuseBaseRootFixpoint,
        keepProbingEligible = keepProbingEligible,
        admitMaterialization = admitMaterialization,
        observation = observation,
    )

    fun beginTransaction() {
        check(activeTransaction == null) { "nested PresolveMatrix transactions are not supported" }
        activeTransaction = MatrixUndoJournal(
            savedSlotCount = slotCount,
            savedLiveSlotCount = liveSlotCount,
            savedLiveRowCount = liveRowCount,
            savedLiveNonLinearCount = liveNonLinearCount,
            savedLiveClauseCount = liveClauseCount,
            savedLiveTermCount = liveTermCount,
            savedLiveClauseTermCount = liveClauseTermCount,
            savedModified = modified,
            savedMatrixInfeasible = matrixInfeasible,
            savedObjective = objective,
            savedObjectiveOffset = objectiveOffset,
            savedRebuildSize = rebuildStack.size,
            savedLogHead = syncedCursor(),
            savedColumnsInfeasible = columns.infeasible,
            savedNumBoolVars = columns.numBoolVars,
            savedBoolColumnsModified = columns.boolColumnsModified,
        )
    }

    fun commitTransaction() {
        checkNotNull(activeTransaction) { "no active PresolveMatrix transaction to commit" }
        activeTransaction = null
    }

    fun rollbackTransaction() {
        val journal = checkNotNull(activeTransaction) { "no active PresolveMatrix transaction to roll back" }
        activeTransaction = null
        for (i in journal.entries.size - 1 downTo 0) {
            when (val entry = journal.entries[i]) {
                is MatrixUndoJournal.Entry.BoolCol -> columns.restore(entry)
                is MatrixUndoJournal.Entry.BoolPinFlags -> columns.restore(entry)
                is MatrixUndoJournal.Entry.IntCol -> columns.restore(entry)
                is MatrixUndoJournal.Entry.RealCol -> columns.restore(entry)
                is MatrixUndoJournal.Entry.AddedSlot -> {
                    if (entry.row != null) {
                        occurrences.rollbackAddedRow(entry.slot, entry.row)
                    } else if (entry.factor != null) {
                        occurrences.rollbackAddedFactor(entry.slot, entry.factor)
                    }
                }
                is MatrixUndoJournal.Entry.TombstonedSlot -> {
                    tombstones.clear(entry.slot)
                    rows[entry.slot] = entry.row
                    factors[entry.slot] = entry.factor
                    origins[entry.slot] = entry.origin
                    if (entry.row != null) {
                        occurrences.restoreTombstonedRow(entry.row)
                    } else if (entry.factor != null) {
                        occurrences.restoreTombstonedFactor(entry.factor)
                    }
                }
                is MatrixUndoJournal.Entry.ReplacedRow -> {
                    occurrences.updateRow(entry.slot, entry.newRow, entry.oldRow)
                    rows[entry.slot] = entry.oldRow
                    origins[entry.slot] = entry.oldOrigin
                }
                is MatrixUndoJournal.Entry.ReplacedFactor -> {
                    occurrences.updateFactor(entry.slot, entry.newFactor, entry.oldFactor)
                    factors[entry.slot] = entry.oldFactor
                }
            }
        }
        while (rows.size > journal.savedSlotCount) {
            rows.removeLast()
            factors.removeLast()
            origins.removeLast()
        }
        sourceFactorIds.truncateTo(journal.savedSlotCount)
        tombstones.resize(journal.savedSlotCount)
        impliedFlags.resize(journal.savedSlotCount)
        while (rebuildStack.size > journal.savedRebuildSize) {
            rebuildStack.removeAt(rebuildStack.size - 1)
        }
        changeLog.truncate(journal.savedLogHead)
        if (columns.numBoolVars > journal.savedNumBoolVars) {
            occurrences.shrinkBoolVars(journal.savedNumBoolVars)
            changeLog.shrinkBoolVars(journal.savedNumBoolVars)
            columns.shrinkBoolColumns(journal.savedNumBoolVars, journal.savedBoolColumnsModified)
        }
        liveSlotCount = journal.savedLiveSlotCount
        liveRowCount = journal.savedLiveRowCount
        liveNonLinearCount = journal.savedLiveNonLinearCount
        liveClauseCount = journal.savedLiveClauseCount
        liveTermCount = journal.savedLiveTermCount
        liveClauseTermCount = journal.savedLiveClauseTermCount
        modified = journal.savedModified
        matrixInfeasible = journal.savedMatrixInfeasible
        objective = journal.savedObjective
        objectiveOffset = journal.savedObjectiveOffset
        columns.restoreInfeasible(journal.savedColumnsInfeasible)
    }

    // Runs block inside a transaction, committing only when block returns non-null and control has not stopped.
    // On null return, interruption or exception, rolls back all matrix mutations while retaining charged work.
    inline fun <T : Any> runTransaction(
        control: ExecutionControl = ExecutionControl.Never,
        block: () -> T?,
    ): T? {
        if (control.presolveStoppedImmediately()) return null
        beginTransaction()
        var succeeded = false
        try {
            val result = block() ?: return null
            if (control.presolveStoppedImmediately()) return null
            commitTransaction()
            succeeded = true
            return result
        } finally {
            if (!succeeded && inTransaction) rollbackTransaction()
        }
    }

    companion object {
        internal fun recordRowVisit(control: ExecutionControl, count: Long) {
            control.presolveBudget()?.activeInvocation?.let { inv ->
                inv.rowVisits = saturatedAdd(inv.rowVisits, count)
            }
        }
    }
}
