package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList

// Single shared variable-to-slot occurrence index across Bool, Int and Real namespaces,
// covering both MatrixRow slots and non-linear Factor slots with exact O(1) live degrees.
internal class MatrixOccurrenceIndex(
    numBoolVars: Int,
    val numIntVars: Int,
    val numRealVars: Int,
    eagerRemoveLimit: Int = PresolveTuning.DEFAULT.occurrenceEagerRemoveLimit,
    compactRatio: Int = PresolveTuning.DEFAULT.occurrenceCompactRatio,
) {
    var numBoolVars: Int = numBoolVars
        private set

    private val boolDroppedToTwo = IntArrayList(0)
    internal var boolDropReadPos: Int = 0
        private set

    private val bools = ColumnOccurrences(numBoolVars, eagerRemoveLimit, compactRatio, boolDroppedToTwo)
    private val ints = ColumnOccurrences(numIntVars, eagerRemoveLimit, compactRatio)
    private val reals = ColumnOccurrences(numRealVars, eagerRemoveLimit, compactRatio)

    internal val boolDropLogSize: Int get() = boolDroppedToTwo.size

    internal fun boolDroppedAt(index: Int): Int = boolDroppedToTwo[index]

    internal fun acknowledgeBoolDroppedToTwo(pos: Int) {
        if (pos > boolDropReadPos) boolDropReadPos = minOf(pos, boolDroppedToTwo.size)
        if (boolDropReadPos == boolDroppedToTwo.size) {
            boolDroppedToTwo.clear()
            boolDropReadPos = 0
        }
    }

    // Deduplicate during factor indexing and list compaction.
    private val varMarks = GenerationMarks(maxOf(numBoolVars, numIntVars, numRealVars))
    private val slotMarks = GenerationMarks(16)

    fun boolDegree(v: Int): Int = bools.degree(v)

    fun intDegree(v: Int): Int = ints.degree(v)

    fun realDegree(r: Int): Int = reals.degree(r)

    fun degree(term: Int): Int = atTerm(term) { columns, v -> columns.degree(v) }

    internal fun growBoolVars(newCount: Int) {
        if (newCount <= numBoolVars) return
        bools.resize(newCount)
        numBoolVars = newCount
        varMarks.ensureCapacity(newCount)
    }

    internal fun shrinkBoolVars(targetCount: Int) {
        if (targetCount >= numBoolVars) return
        bools.resize(targetCount)
        numBoolVars = targetCount
    }

    internal fun indexRow(slot: Int, row: MatrixRow) = forEachColumn(row) { columns, v -> columns.add(v, slot) }

    internal fun unindexRow(row: MatrixRow) = forEachColumn(row) { columns, v -> columns.markTombstoned(v) }

    internal fun restoreTombstonedRow(row: MatrixRow) = forEachColumn(row) { columns, v -> columns.shiftDegree(v, 1) }

    internal fun rollbackAddedRow(slot: Int, row: MatrixRow) =
        forEachColumn(row) { columns, v -> columns.removeEagerly(v, slot) }

    // Incrementally updates occurrence lists and degrees for an in-place edit from oldRow to newRow.
    internal fun updateRow(slot: Int, oldRow: MatrixRow, newRow: MatrixRow) {
        val oldRefs = oldRow.refs
        val newRefs = newRow.refs
        var i = 0
        var j = 0
        while (i < oldRefs.size && j < newRefs.size) {
            val oldRef = oldRefs[i]
            val newRef = newRefs[j]
            val oldKey = MatrixRow.canonicalOrderKey(oldRef)
            val newKey = MatrixRow.canonicalOrderKey(newRef)
            when {
                oldKey == newKey -> {
                    i++
                    j++
                }
                oldKey < newKey -> {
                    removeTermOnEdit(oldRef, slot, newRow)
                    i++
                }
                else -> {
                    addTermOnEdit(newRef, slot, oldRow)
                    j++
                }
            }
        }
        while (i < oldRefs.size) removeTermOnEdit(oldRefs[i++], slot, newRow)
        while (j < newRefs.size) addTermOnEdit(newRefs[j++], slot, oldRow)
        val oldAct = oldRow.activator
        val newAct = newRow.activator
        if (oldAct != newAct) {
            if (oldAct != LinearRow.ALWAYS && !oldRow.containsBoolTerm(oldAct) && !newRow.containsBoolTerm(oldAct)) {
                bools.removeOnEdit(oldAct, slot)
            }
            if (newAct != LinearRow.ALWAYS && !newRow.containsBoolTerm(newAct) && !oldRow.containsBoolTerm(newAct)) {
                bools.add(newAct, slot)
            }
        }
    }

    internal fun indexFactor(slot: Int, factor: Factor): Int =
        forEachColumn(factor) { columns, v -> columns.add(v, slot) }

    internal fun unindexFactor(factor: Factor): Int = forEachColumn(factor) { columns, v -> columns.markTombstoned(v) }

    internal fun restoreTombstonedFactor(factor: Factor): Int =
        forEachColumn(factor) { columns, v -> columns.shiftDegree(v, 1) }

    internal fun updateFactor(slot: Int, oldFactor: Factor, newFactor: Factor): Int {
        val oldCount = forEachColumn(oldFactor) { columns, v -> columns.removeOnEdit(v, slot) }
        return indexFactor(slot, newFactor) - oldCount
    }

    internal fun rollbackAddedFactor(slot: Int, factor: Factor) {
        forEachColumn(factor) { columns, v -> columns.removeEagerly(v, slot) }
    }

    private inline fun <T> atTerm(ref: Int, action: (ColumnOccurrences, Int) -> T): T = when {
        Term.isBool(ref) -> action(bools, Lit.variable(Term.lit(ref)))
        Term.isInt(ref) -> action(ints, Term.intVar(ref))
        else -> action(reals, Term.realVar(ref))
    }

    private inline fun forEachColumn(row: MatrixRow, action: (ColumnOccurrences, Int) -> Unit) {
        for (ref in row.refs) atTerm(ref, action)
        val act = row.activator
        if (act != LinearRow.ALWAYS && !row.containsBoolTerm(act)) action(bools, act)
    }

    // Visits each distinct column of [factor] once and returns how many there are.
    private inline fun forEachColumn(factor: Factor, action: (ColumnOccurrences, Int) -> Unit): Int {
        if (factor is Clause && !factor.tautological) {
            val lits = factor.literals
            for (lit in lits) action(bools, Lit.variable(lit))
            return lits.size
        }
        var count = forEachDistinct(bools, factor.boolVars, action)
        if (numIntVars > 0) count += forEachDistinct(ints, factor.intVars, action)
        if (numRealVars > 0) count += forEachDistinct(reals, factor.variables.reals, action)
        return count
    }

    private inline fun forEachDistinct(
        columns: ColumnOccurrences,
        variables: IntArray,
        action: (ColumnOccurrences, Int) -> Unit,
    ): Int {
        if (variables.isEmpty()) return 0
        varMarks.clear()
        var count = 0
        for (v in variables) {
            if (!varMarks.add(v)) continue
            action(columns, v)
            count++
        }
        return count
    }

    internal fun liveBoolSlots(v: Int, matrix: PresolveMatrix, control: ExecutionControl): IntArray =
        collectLiveSlots(bools, v, matrix, control) { slot -> matrix.slotMentionsBool(slot, v) }

    internal fun collectLiveBoolSlotsInto(
        v: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        out: IntArrayList,
    ) {
        out.clear()
        val list = bools.slots(v) ?: return
        if (list.size == 0) return
        if (bools.degree(v) == 0) {
            if (!matrix.inTransaction) {
                bools.takeDirty(v)
                list.truncateTo(0)
            }
            return
        }
        forEachLiveSlot(bools, v, matrix, control, { slot -> matrix.slotMentionsBool(slot, v) }) { slot ->
            out.add(slot)
            true
        }
    }

    internal fun liveIntSlots(v: Int, matrix: PresolveMatrix, control: ExecutionControl): IntArray =
        collectLiveSlots(ints, v, matrix, control) { slot -> matrix.slotMentionsInt(slot, v) }

    internal fun liveRealSlots(r: Int, matrix: PresolveMatrix, control: ExecutionControl): IntArray =
        collectLiveSlots(reals, r, matrix, control) { slot -> matrix.slotMentionsReal(slot, r) }

    internal inline fun forEachBoolSlot(
        v: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean = forEachLiveSlot(bools, v, matrix, control, { slot -> matrix.slotMentionsBool(slot, v) }, action)

    internal inline fun forEachIntSlot(
        v: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean = forEachLiveSlot(ints, v, matrix, control, { slot -> matrix.slotMentionsInt(slot, v) }, action)

    internal inline fun forEachRealSlot(
        r: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean = forEachLiveSlot(reals, r, matrix, control, { slot -> matrix.slotMentionsReal(slot, r) }, action)

    private inline fun collectLiveSlots(
        columns: ColumnOccurrences,
        variable: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        mentions: (Int) -> Boolean,
    ): IntArray {
        val list = columns.slots(variable)
        if (list == null || list.size == 0) return EMPTY_SLOTS
        if (columns.degree(variable) == 0) {
            if (!matrix.inTransaction) {
                columns.takeDirty(variable)
                list.truncateTo(0)
            }
            return EMPTY_SLOTS
        }
        val out = IntArrayList(columns.degree(variable))
        forEachLiveSlot(columns, variable, matrix, control, mentions) { slot ->
            out.add(slot)
            true
        }
        return out.toIntArray()
    }

    private inline fun forEachLiveSlot(
        columns: ColumnOccurrences,
        variable: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        mentions: (Int) -> Boolean,
        action: (Int) -> Boolean,
    ): Boolean {
        val list = columns.slots(variable) ?: return true
        if (columns.degree(variable) == 0) {
            if (!matrix.inTransaction) {
                columns.takeDirty(variable)
                list.truncateTo(0)
            }
            return true
        }
        if (columns.takeDirty(variable)) {
            if (compact(list, matrix, mentions, keepTombstoned = matrix.inTransaction)) {
                columns.markDirty(variable)
            }
        }
        control.charge(1L)
        var i = 0
        while (i < list.size) {
            control.charge(1L)
            val slot = list[i++]
            if (!matrix.isLive(slot)) continue
            if (!action(slot)) return false
        }
        return true
    }

    private inline fun compact(
        list: IntArrayList,
        matrix: PresolveMatrix,
        mentions: (Int) -> Boolean,
        keepTombstoned: Boolean,
    ): Boolean {
        slotMarks.ensureCapacity(matrix.slotCount)
        slotMarks.clear()
        var write = 0
        var retainedTombstoned = false
        for (read in 0 until list.size) {
            val slot = list[read]
            if (slot >= matrix.slotCount || slot in slotMarks) continue
            val live = matrix.isLive(slot)
            val keep = if (live) mentions(slot) else keepTombstoned
            if (keep) {
                if (!live) retainedTombstoned = true
                slotMarks.add(slot)
                list[write++] = slot
            }
        }
        list.truncateTo(write)
        return retainedTombstoned
    }

    // A Boolean term that is also the other row's activator keeps its occurrence across the edit.
    private fun addTermOnEdit(ref: Int, slot: Int, oldRow: MatrixRow) {
        if (Term.isBool(ref) && Lit.variable(Term.lit(ref)) == oldRow.activator) return
        atTerm(ref) { columns, v -> columns.add(v, slot) }
    }

    private fun removeTermOnEdit(ref: Int, slot: Int, newRow: MatrixRow) {
        if (Term.isBool(ref) && Lit.variable(Term.lit(ref)) == newRow.activator) return
        atTerm(ref) { columns, v -> columns.removeOnEdit(v, slot) }
    }

    companion object {
        private val EMPTY_SLOTS = IntArray(0)
    }
}

// Occurrence lists and exact live degrees of the columns in one variable namespace.
internal class ColumnOccurrences(
    count: Int,
    private val eagerRemoveLimit: Int = PresolveTuning.DEFAULT.occurrenceEagerRemoveLimit,
    private val compactRatio: Int = PresolveTuning.DEFAULT.occurrenceCompactRatio,
    private val droppedToTwo: IntArrayList? = null,
) {
    private var slots: Array<IntArrayList?> = arrayOfNulls(count)
    private var degrees = IntArray(count)

    // Marks columns whose occurrence list may contain stale, tombstoned, or duplicate entries.
    private var dirty = Bits(count)

    fun degree(v: Int): Int = degrees[v]

    fun slots(v: Int): IntArrayList? = slots[v]

    fun markDirty(v: Int) {
        dirty.set(v)
    }

    fun takeDirty(v: Int): Boolean = dirty[v].also { if (it) dirty.clear(v) }

    fun resize(count: Int) {
        val kept = minOf(count, slots.size)
        slots = slots.copyOf(count)
        degrees = degrees.copyOf(count)
        val nextDirty = Bits(count)
        for (v in 0 until kept) {
            if (dirty[v]) nextDirty.set(v)
        }
        dirty = nextDirty
    }

    fun shiftDegree(v: Int, delta: Int) {
        degrees[v] += delta
    }

    fun markTombstoned(v: Int) {
        val next = degrees[v] - 1
        degrees[v] = next
        if (next == 2) droppedToTwo?.add(v)
        val list = slots[v] ?: return
        if (list.size.toLong() >= next.toLong() * compactRatio) dirty.set(v)
    }

    fun add(v: Int, slot: Int) {
        val list = slots[v] ?: IntArrayList(4).also { slots[v] = it }
        list.add(slot)
        degrees[v]++
    }

    fun removeOnEdit(v: Int, slot: Int) {
        val next = degrees[v] - 1
        degrees[v] = next
        if (next == 2) droppedToTwo?.add(v)
        val list = slots[v] ?: return
        if (list.size <= eagerRemoveLimit) list.removeValueSwap(slot) else dirty.set(v)
    }

    fun removeEagerly(v: Int, slot: Int) {
        val next = degrees[v] - 1
        degrees[v] = next
        if (next == 2) droppedToTwo?.add(v)
        slots[v]?.removeValueSwap(slot)
    }
}
