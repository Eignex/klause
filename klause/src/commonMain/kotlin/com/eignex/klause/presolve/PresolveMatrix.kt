package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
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
    val savedLiveTermCount: Long,
    val savedLiveClauseTermCount: Long,
    val savedModified: Boolean,
    val savedMatrixInfeasible: Boolean,
    val savedObjective: LinearObjective?,
    val savedRebuildSize: Int,
    val savedSlotLogSize: Int,
    val savedBoolColLogSize: Int,
    val savedIntColLogSize: Int,
    val savedRealColLogSize: Int,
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

        data object InfeasibleLatch : Entry
    }

    val entries = ArrayList<Entry>()

    fun recordBool(
        v: Int,
        state: Byte,
        wasInitial: Boolean,
        pinCount: Int,
        modified: Boolean,
        infeasible: Boolean,
    ) {
        entries.add(Entry.BoolCol(v, state, wasInitial, pinCount, modified, infeasible))
    }

    fun recordInt(
        v: Int,
        lo: Long,
        hi: Long,
        openLo: Boolean,
        openHi: Boolean,
        domain: IntDomain?,
        modified: Boolean,
        widened: Boolean,
        infeasible: Boolean,
    ) {
        entries.add(Entry.IntCol(v, lo, hi, openLo, openHi, domain, modified, widened, infeasible))
    }

    fun recordReal(r: Int, lo: Double, hi: Double, modified: Boolean, infeasible: Boolean) {
        entries.add(Entry.RealCol(r, lo, hi, modified, infeasible))
    }

    fun recordAddedSlot(slot: Int, row: MatrixRow?, factor: Factor?) {
        entries.add(Entry.AddedSlot(slot, row, factor))
    }

    fun recordTombstonedSlot(slot: Int, row: MatrixRow?, factor: Factor?, origin: Factor?) {
        entries.add(Entry.TombstonedSlot(slot, row, factor, origin))
    }

    fun recordReplacedRow(slot: Int, oldRow: MatrixRow, newRow: MatrixRow, oldOrigin: Factor?) {
        entries.add(Entry.ReplacedRow(slot, oldRow, newRow, oldOrigin))
    }

    fun recordReplacedFactor(slot: Int, oldFactor: Factor, newFactor: Factor) {
        entries.add(Entry.ReplacedFactor(slot, oldFactor, newFactor))
    }

    fun recordBoolPinFlags(v: Int, consumed: Boolean, eliminated: Boolean) {
        entries.add(Entry.BoolPinFlags(v, consumed, eliminated))
    }

    fun recordMatrixInfeasible() {
        entries.add(Entry.InfeasibleLatch)
    }
}

// Session-owned mutable presolve matrix holding column state across Bool, Int and Real namespaces,
// a stable monotonic slot table of canonical MatrixRows and non-linear Factors, a single shared
// occurrence index, append-only change logs with per-pass cursors, the active LinearObjective,
// and the SourceRebuilds stack.
internal class PresolveMatrix internal constructor(
    val source: Problem,
    val columns: MatrixColumns,
    initialObjective: LinearObjective? = null,
) {
    val numBoolVars: Int get() = columns.numBoolVars
    val numIntVars: Int get() = columns.numIntVars
    val numRealVars: Int get() = columns.numRealVars

    val occurrences = MatrixOccurrenceIndex(numBoolVars, numIntVars, numRealVars)
    internal val changeLog = MatrixChangeLog(numBoolVars, numIntVars, numRealVars)

    private val rows = ArrayList<MatrixRow?>()
    private val factors = ArrayList<Factor?>()
    private val origins = ArrayList<Factor?>()
    private val tombstones = DynamicBits()
    private val impliedFlags = DynamicBits()

    private val rebuildStack = ArrayList<SourceRebuilds>()

    var objective: LinearObjective? = initialObjective
        private set

    val slotCount: Int get() = rows.size

    var liveSlotCount: Int = 0
        private set

    var liveRowCount: Int = 0
        private set

    var liveNonLinearCount: Int = 0
        private set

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

    internal fun markModified() {
        modified = true
    }

    fun markInfeasible() {
        activeTransaction?.recordMatrixInfeasible()
        matrixInfeasible = true
        modified = true
    }

    fun setObjective(next: LinearObjective?) {
        if (objective === next) return
        objective = next
        modified = true
    }

    fun pushRebuild(rebuilds: SourceRebuilds) {
        if (rebuilds.isEmpty) return
        for (step in rebuilds.steps) {
            when (step) {
                is RebuildStep.SatisfyClauses -> markBoolEliminated(step.variable)
                is RebuildStep.CopyLiteral -> markBoolEliminated(step.variable)
                is RebuildStep.ComparisonValue -> markBoolEliminated(step.variable)
                is RebuildStep.RepairClause -> if (step.clause.size == 1) markBoolEliminated(Lit.variable(step.literal))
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

    val rebuildCount: Int get() = rebuildStack.size

    fun composedRebuilds(): SourceRebuilds =
        if (rebuildStack.isEmpty()) SourceRebuilds.NONE else SourceRebuilds.compose(rebuildStack)

    fun rebuildsSince(startIndex: Int): SourceRebuilds =
        if (startIndex >= rebuildStack.size) {
            SourceRebuilds.NONE
        } else {
            SourceRebuilds.compose(rebuildStack.subList(startIndex, rebuildStack.size))
        }

    fun isLive(slot: Int): Boolean = slot in 0 until slotCount && !tombstones[slot]

    fun isRow(slot: Int): Boolean = isLive(slot) && rows[slot] != null

    fun isNonLinear(slot: Int): Boolean = isLive(slot) && factors[slot] != null

    fun isIndicatorSlot(slot: Int): Boolean {
        val factor = factorOrNull(slot) ?: return false
        return factor is LinearIndicator || factor is LinearIntervalIndicator ||
            (factor is Linear && factor.isImplied)
    }

    fun isImplied(slot: Int): Boolean = slot in 0 until slotCount && impliedFlags[slot]

    fun rowOrNull(slot: Int): MatrixRow? = if (isLive(slot)) rows[slot] else null

    fun factorOrNull(slot: Int): Factor? = if (isLive(slot)) factors[slot] else null

    internal fun originOrNull(slot: Int): Factor? = if (isLive(slot)) origins[slot] else null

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

    fun tightenIntLower(v: Int, newLower: Long, control: ExecutionControl = ExecutionControl.Never): Boolean {
        control.charge(1L)
        if (!columns.tightenIntLower(v, newLower, activeTransaction)) return false
        changeLog.recordIntCol(v)
        modified = true
        return true
    }

    fun tightenIntUpper(v: Int, newUpper: Long, control: ExecutionControl = ExecutionControl.Never): Boolean {
        control.charge(1L)
        if (!columns.tightenIntUpper(v, newUpper, activeTransaction)) return false
        changeLog.recordIntCol(v)
        modified = true
        return true
    }

    fun excludeIntValue(v: Int, value: Long, control: ExecutionControl = ExecutionControl.Never): IntExcludeResult {
        control.charge(1L)
        val result = columns.excludeIntValue(v, value, activeTransaction)
        if (result == IntExcludeResult.EXCLUDED || result == IntExcludeResult.INFEASIBLE) {
            changeLog.recordIntCol(v)
            modified = true
        }
        return result
    }

    fun excludeIntValues(
        v: Int,
        values: LongArray,
        control: ExecutionControl = ExecutionControl.Never,
    ): IntExcludeResult {
        control.charge(1L)
        val result = columns.excludeIntValues(v, values, activeTransaction)
        if (result == IntExcludeResult.EXCLUDED || result == IntExcludeResult.INFEASIBLE) {
            changeLog.recordIntCol(v)
            modified = true
        }
        return result
    }

    internal fun syncFiniteIntDomain(
        v: Int,
        domain: IntDomain,
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        control.charge(1L)
        if (!columns.syncFiniteIntDomain(v, domain, activeTransaction)) return false
        changeLog.recordIntCol(v)
        return true
    }

    fun restrictIntDomain(
        v: Int,
        domain: IntDomain,
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        control.charge(1L)
        if (!columns.syncFiniteIntDomain(v, domain, activeTransaction)) return false
        changeLog.recordIntCol(v)
        modified = true
        return true
    }

    fun widenIntColumn(
        v: Int,
        newLower: Long,
        newUpper: Long,
        control: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        control.charge(1L)
        if (!columns.widenIntDomain(v, newLower, newUpper, activeTransaction)) return false
        changeLog.recordIntCol(v)
        modified = true
        return true
    }

    fun tightenRealLower(r: Int, newLower: Double, control: ExecutionControl = ExecutionControl.Never): Boolean {
        control.charge(1L)
        if (!columns.tightenRealLower(r, newLower, activeTransaction)) return false
        changeLog.recordRealCol(r)
        modified = true
        return true
    }

    fun tightenRealUpper(r: Int, newUpper: Double, control: ExecutionControl = ExecutionControl.Never): Boolean {
        control.charge(1L)
        if (!columns.tightenRealUpper(r, newUpper, activeTransaction)) return false
        changeLog.recordRealCol(r)
        modified = true
        return true
    }

    // Adds a MatrixRow, folding unconditional 0/1-var rows directly into column bounds when foldSingleVar is true.
    // Returns the allocated slot id, or -1 if the row was folded/tombstoned immediately.
    fun addRow(
        row: MatrixRow,
        implied: Boolean = false,
        origin: Factor? = null,
        foldSingleVar: Boolean = true,
        markAsModified: Boolean = true,
        control: ExecutionControl = ExecutionControl.Never,
    ): Int {
        control.charge(1L + row.size)
        var toStore = row
        var rowOrigin = origin
        if (foldSingleVar && (row.size == 0 || (row.isUnconditional && row.size == 1))) {
            when (val folded = row.foldUnconditional(columns, activeTransaction)) {
                is RowFoldResult.Tombstone -> {
                    recordFoldColumnChange(folded.changedBool, folded.changedInt, folded.changedReal)
                    modified = true
                    return -1
                }
                is RowFoldResult.Retain -> {
                    recordFoldColumnChange(folded.changedBool, folded.changedInt, folded.changedReal)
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
        tombstones.add(false)
        impliedFlags.add(implied)
        occurrences.indexRow(slot, toStore)
        liveSlotCount++
        liveRowCount++
        liveTermCount += toStore.size.toLong()
        changeLog.recordSlot(slot)
        activeTransaction?.recordAddedSlot(slot, toStore, null)
        if (markAsModified) modified = true
        return slot
    }

    fun addFactor(
        factor: Factor,
        implied: Boolean = false,
        markAsModified: Boolean = true,
        control: ExecutionControl = ExecutionControl.Never,
    ): Int {
        val slot = rows.size
        rows.add(null)
        factors.add(factor)
        origins.add(null)
        tombstones.add(false)
        impliedFlags.add(implied)
        val indexedVars = occurrences.indexFactor(slot, factor)
        control.charge(1L + indexedVars)
        liveSlotCount++
        liveNonLinearCount++
        liveTermCount += indexedVars.toLong()
        if (factor is Clause) liveClauseTermCount += indexedVars.toLong()
        changeLog.recordSlot(slot)
        activeTransaction?.recordAddedSlot(slot, null, factor)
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
        if (foldSingleVar && (newRow.size == 0 || (newRow.isUnconditional && newRow.size == 1))) {
            when (val folded = newRow.foldUnconditional(columns, activeTransaction)) {
                is RowFoldResult.Tombstone -> {
                    recordFoldColumnChange(folded.changedBool, folded.changedInt, folded.changedReal)
                    tombstone(slot, control)
                    return false
                }
                is RowFoldResult.Retain -> {
                    recordFoldColumnChange(folded.changedBool, folded.changedInt, folded.changedReal)
                    if (folded.row !== newRow) nextOrigin = null
                    toStore = folded.row
                }
            }
        }
        val oldOrigin = origins[slot]
        activeTransaction?.recordReplacedRow(slot, oldRow, toStore, oldOrigin)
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
        activeTransaction?.recordReplacedFactor(slot, oldFactor, newFactor)
        val delta = occurrences.updateFactor(slot, oldFactor, newFactor)
        factors[slot] = newFactor
        liveTermCount += delta.toLong()
        if (oldFactor is Clause) liveClauseTermCount -= oldFactor.boolVars.size.toLong()
        if (newFactor is Clause) liveClauseTermCount += newFactor.boolVars.size.toLong()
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
        activeTransaction?.recordTombstonedSlot(slot, row, factor, origin)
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
            if (factor is Clause) liveClauseTermCount -= weight.toLong()
        }
        changeLog.recordSlot(slot)
        modified = true
    }

    private fun recordFoldColumnChange(changedBool: Int, changedInt: Int, changedReal: Int) {
        if (changedBool >= 0) changeLog.recordBoolCol(changedBool)
        if (changedInt >= 0) changeLog.recordIntCol(changedInt)
        if (changedReal >= 0) changeLog.recordRealCol(changedReal)
    }

    // Folds a 0/1-variable unconditional row in place, updating column bounds and changeLog consistently.
    // Returns true if the slot was modified or tombstoned.
    fun foldSlot(slot: Int, control: ExecutionControl = ExecutionControl.Never): Boolean {
        val row = rowOrNull(slot) ?: return false
        if (row.size != 0 && !(row.isUnconditional && row.size == 1)) return false
        control.charge(1L + row.size)
        return when (val folded = row.foldUnconditional(columns, activeTransaction)) {
            is RowFoldResult.Tombstone -> {
                recordFoldColumnChange(folded.changedBool, folded.changedInt, folded.changedReal)
                tombstone(slot, control)
                true
            }
            is RowFoldResult.Retain -> {
                val colChanged = folded.changedBool >= 0 || folded.changedInt >= 0 || folded.changedReal >= 0
                recordFoldColumnChange(folded.changedBool, folded.changedInt, folded.changedReal)
                if (folded.row !== row) {
                    replaceRow(slot, folded.row, foldSingleVar = false, control = control)
                    true
                } else {
                    if (colChanged) modified = true
                    colChanged
                }
            }
        }
    }

    // Substitutes fixed columns into a single live slot (or specializes a LinearIndicator/LinearIntervalIndicator).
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

    private fun specializeIndicatorSlot(slot: Int, factor: Factor, control: ExecutionControl): Boolean = when (factor) {
        is Linear -> if (factor.isImplied) {
            control.charge(1L)
            val lit = factor.activatorLit
            val pinned = columns.boolValueOrNull(Lit.variable(lit))
            when {
                pinned != null && pinned == Lit.isPositive(lit) -> {
                    val wasImplied = isImplied(slot)
                    tombstone(slot, control)
                    addRow(
                        row = PresolveMatrixCodec.rowFromLinearUnconditional(factor),
                        implied = wasImplied,
                        origin = null,
                        foldSingleVar = true,
                        control = control,
                    )
                    true
                }
                pinned != null && pinned != Lit.isPositive(lit) -> {
                    tombstone(slot, control)
                    true
                }
                else -> false
            }
        } else {
            false
        }

        is LinearIndicator -> {
            control.charge(1L)
            val trigger = if (factor.whenOne) 1L else 0L
            when {
                columns.isIntFixed(factor.indicator) && columns.intFixedValue(factor.indicator) == trigger -> {
                    val wasImplied = isImplied(slot)
                    tombstone(slot, control)
                    addRow(
                        row = PresolveMatrixCodec.rowFromExactLinear(factor.row),
                        implied = wasImplied,
                        origin = null,
                        foldSingleVar = true,
                        control = control,
                    )
                    true
                }
                columns.isIntValueExcluded(factor.indicator, trigger) -> {
                    tombstone(slot, control)
                    true
                }
                else -> false
            }
        }

        is LinearIntervalIndicator -> {
            control.charge(1L)
            val trigger = if (factor.whenOne) 1L else 0L
            when {
                columns.isIntFixed(factor.indicator) && columns.intFixedValue(factor.indicator) == trigger -> {
                    val wasImplied = isImplied(slot)
                    tombstone(slot, control)
                    addRow(
                        row = PresolveMatrixCodec.rowFromExactLinearInterval(factor.row),
                        implied = wasImplied,
                        origin = null,
                        foldSingleVar = true,
                        control = control,
                    )
                    true
                }
                columns.isIntValueExcluded(factor.indicator, trigger) -> {
                    tombstone(slot, control)
                    true
                }
                else -> false
            }
        }

        else -> false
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
                if (!queuedInt[v] && occurrences.intDegree(v) > 0 &&
                    (columns.isIntFixed(v) || columns.isIntValueExcluded(v, 0L) || columns.isIntValueExcluded(v, 1L))
                ) {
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

            val colWatch = MatrixChangeCursor(
                slotPos = changeLog.slotLogSize,
                boolColPos = changeLog.boolColLogSize,
                intColPos = changeLog.intColLogSize,
                realColPos = changeLog.realColLogSize,
            )

            fun harvestNewlyFixed() {
                for (b in changeLog.drainBoolCols(colWatch)) {
                    queuedBool.clear(b)
                    enqueueBool(b)
                }
                for (v in changeLog.drainIntCols(colWatch)) {
                    queuedInt.clear(v)
                    enqueueInt(v)
                }
                for (r in changeLog.drainRealCols(colWatch)) {
                    queuedReal.clear(r)
                    enqueueReal(r)
                }
            }

            var bi = 0
            var ii = 0
            var ri = 0
            while (!infeasible && (bi < boolQueue.size || ii < intQueue.size || ri < realQueue.size)) {
                if (scan.poll()) return false
                when {
                    bi < boolQueue.size -> {
                        val b = boolQueue[bi++]
                        val slots = occurrences.liveBoolSlots(b, this, scan)
                        for (slot in slots) {
                            if (scan.poll()) return false
                            if (infeasible) break
                            if (substituteFixedInSlot(slot, scan)) harvestNewlyFixed()
                        }
                    }
                    ii < intQueue.size -> {
                        val v = intQueue[ii++]
                        val slots = occurrences.liveIntSlots(v, this, scan)
                        for (slot in slots) {
                            if (scan.poll()) return false
                            if (infeasible) break
                            if (substituteFixedInSlot(slot, scan)) harvestNewlyFixed()
                        }
                    }
                    else -> {
                        val r = realQueue[ri++]
                        val slots = occurrences.liveRealSlots(r, this, scan)
                        for (slot in slots) {
                            if (scan.poll()) return false
                            if (infeasible) break
                            if (substituteFixedInSlot(slot, scan)) harvestNewlyFixed()
                        }
                    }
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
                val row = rowOrNull(slot) ?: continue
                if (row.size == 0 || (row.isUnconditional && row.size == 1)) {
                    if (foldSlot(slot, scan)) changed = true
                }
            }
            if (changed && !infeasible && !scan.poll()) {
                propagateFixedColumns(scan)
            }
        }
        return changed
    }

    fun newCursor(): MatrixChangeCursor = MatrixChangeCursor()

    fun syncCursor(cursor: MatrixChangeCursor) {
        changeLog.syncToHead(cursor)
    }

    fun drainChangedRows(cursor: MatrixChangeCursor, control: ExecutionControl = ExecutionControl.Never): IntArray {
        val result = changeLog.drainSlots(cursor, slotCount) { isRow(it) }
        control.charge(1L + result.size)
        return result
    }

    fun drainChangedSlots(cursor: MatrixChangeCursor, control: ExecutionControl = ExecutionControl.Never): IntArray {
        val result = changeLog.drainSlots(cursor, slotCount) { isLive(it) }
        control.charge(1L + result.size)
        return result
    }

    fun drainChangedSlotIds(cursor: MatrixChangeCursor, control: ExecutionControl = ExecutionControl.Never): IntArray {
        val result = changeLog.drainSlotIds(cursor, slotCount) { isLive(it) }
        control.charge(1L + result.size)
        return result
    }

    fun drainChangedBoolCols(cursor: MatrixChangeCursor, control: ExecutionControl = ExecutionControl.Never): IntArray {
        val result = changeLog.drainBoolCols(cursor)
        control.charge(1L + result.size)
        return result
    }

    fun drainChangedIntCols(cursor: MatrixChangeCursor, control: ExecutionControl = ExecutionControl.Never): IntArray {
        val result = changeLog.drainIntCols(cursor)
        control.charge(1L + result.size)
        return result
    }

    fun drainChangedRealCols(cursor: MatrixChangeCursor, control: ExecutionControl = ExecutionControl.Never): IntArray {
        val result = changeLog.drainRealCols(cursor)
        control.charge(1L + result.size)
        return result
    }

    fun liveBoolSlots(v: Int, control: ExecutionControl = ExecutionControl.Never): IntArray =
        occurrences.liveBoolSlots(v, this, control)

    fun liveIntSlots(v: Int, control: ExecutionControl = ExecutionControl.Never): IntArray =
        occurrences.liveIntSlots(v, this, control)

    fun liveRealSlots(r: Int, control: ExecutionControl = ExecutionControl.Never): IntArray =
        occurrences.liveRealSlots(r, this, control)

    fun beginTransaction() {
        check(activeTransaction == null) { "nested PresolveMatrix transactions are not supported" }
        activeTransaction = MatrixUndoJournal(
            savedSlotCount = slotCount,
            savedLiveSlotCount = liveSlotCount,
            savedLiveRowCount = liveRowCount,
            savedLiveNonLinearCount = liveNonLinearCount,
            savedLiveTermCount = liveTermCount,
            savedLiveClauseTermCount = liveClauseTermCount,
            savedModified = modified,
            savedMatrixInfeasible = matrixInfeasible,
            savedObjective = objective,
            savedRebuildSize = rebuildStack.size,
            savedSlotLogSize = changeLog.slotLogSize,
            savedBoolColLogSize = changeLog.boolColLogSize,
            savedIntColLogSize = changeLog.intColLogSize,
            savedRealColLogSize = changeLog.realColLogSize,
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
                is MatrixUndoJournal.Entry.BoolCol -> columns.restoreBool(
                    entry.v, entry.state, entry.wasInitial, entry.newBoolPinCount, entry.modified, entry.infeasible,
                )
                is MatrixUndoJournal.Entry.BoolPinFlags -> columns.restoreBoolPinFlags(
                    entry.v, entry.consumed, entry.eliminated,
                )
                is MatrixUndoJournal.Entry.IntCol -> columns.restoreInt(
                    entry.v, entry.lo, entry.hi, entry.openLo, entry.openHi,
                    entry.domain, entry.modified, entry.widened, entry.infeasible,
                )
                is MatrixUndoJournal.Entry.RealCol -> columns.restoreReal(
                    entry.r, entry.lo, entry.hi, entry.modified, entry.infeasible,
                )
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
                MatrixUndoJournal.Entry.InfeasibleLatch -> Unit
            }
        }
        while (rows.size > journal.savedSlotCount) {
            rows.removeAt(rows.size - 1)
            factors.removeAt(factors.size - 1)
            origins.removeAt(origins.size - 1)
        }
        tombstones.resize(journal.savedSlotCount)
        impliedFlags.resize(journal.savedSlotCount)
        while (rebuildStack.size > journal.savedRebuildSize) {
            rebuildStack.removeAt(rebuildStack.size - 1)
        }
        changeLog.truncate(
            journal.savedSlotLogSize,
            journal.savedBoolColLogSize,
            journal.savedIntColLogSize,
            journal.savedRealColLogSize,
        )
        if (columns.numBoolVars > journal.savedNumBoolVars) {
            occurrences.shrinkBoolVars(journal.savedNumBoolVars)
            changeLog.shrinkBoolVars(journal.savedNumBoolVars)
            columns.shrinkBoolColumns(journal.savedNumBoolVars, journal.savedBoolColumnsModified)
        }
        liveSlotCount = journal.savedLiveSlotCount
        liveRowCount = journal.savedLiveRowCount
        liveNonLinearCount = journal.savedLiveNonLinearCount
        liveTermCount = journal.savedLiveTermCount
        liveClauseTermCount = journal.savedLiveClauseTermCount
        modified = journal.savedModified
        matrixInfeasible = journal.savedMatrixInfeasible
        objective = journal.savedObjective
        if (!journal.savedColumnsInfeasible && columns.infeasible) {
            // InfeasibleLatch without a column mutation entry is restored via savedColumnsInfeasible.
            restoreColumnsFeasible()
        }
    }

    private fun restoreColumnsFeasible() {
        columns.restoreInfeasibleFlag(false)
    }

    // Runs block inside a transaction, committing only when block completes and control has not stopped.
    // On interruption or exception, rolls back all matrix mutations while retaining charged work.
    inline fun <T> runTransaction(
        control: ExecutionControl = ExecutionControl.Never,
        block: () -> T,
    ): T? {
        if (control.presolveStopped()) return null
        beginTransaction()
        var succeeded = false
        try {
            val result = block()
            if (control.presolveStopped()) return null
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
