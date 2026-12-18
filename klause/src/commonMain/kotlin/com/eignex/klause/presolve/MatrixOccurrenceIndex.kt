package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList

private const val EAGER_REMOVE_LIMIT = 32

// Single shared variable-to-slot occurrence index across Bool, Int and Real namespaces,
// covering both MatrixRow slots and non-linear Factor slots with exact O(1) live degrees.
internal class MatrixOccurrenceIndex(
    numBoolVars: Int,
    val numIntVars: Int,
    val numRealVars: Int,
) {
    var numBoolVars: Int = numBoolVars
        private set

    private var boolSlots: Array<IntArrayList?> = arrayOfNulls(numBoolVars)
    private val intSlots: Array<IntArrayList?> = arrayOfNulls(numIntVars)
    private val realSlots: Array<IntArrayList?> = arrayOfNulls(numRealVars)

    private var boolDegrees = IntArray(numBoolVars)
    private val intDegrees = IntArray(numIntVars)
    private val realDegrees = IntArray(numRealVars)

    // Marks columns whose occurrence list may contain stale or duplicate live-slot entries after an in-place row edit.
    private var boolDirty = Bits(numBoolVars)
    private val intDirty = Bits(numIntVars)
    private val realDirty = Bits(numRealVars)

    // Reusable O(1)-reset stamp buffers for deduplication during factor indexing and list compaction.
    private var varStamp = IntArray(maxOf(numBoolVars, numIntVars, numRealVars))
    private var varStampGen = 0

    private var slotStamp = IntArray(16)
    private var slotStampGen = 0

    fun boolDegree(v: Int): Int = boolDegrees[v]

    fun intDegree(v: Int): Int = intDegrees[v]

    fun realDegree(r: Int): Int = realDegrees[r]

    fun degree(term: Int): Int = when {
        Term.isBool(term) -> boolDegrees[Lit.variable(Term.lit(term))]
        Term.isInt(term) -> intDegrees[Term.intVar(term)]
        else -> realDegrees[Term.realVar(term)]
    }

    internal fun growBoolVars(newCount: Int) {
        if (newCount <= numBoolVars) return
        boolSlots = boolSlots.copyOf(newCount)
        boolDegrees = boolDegrees.copyOf(newCount)
        val nextDirty = Bits(newCount)
        for (b in 0 until numBoolVars) {
            if (boolDirty[b]) nextDirty.set(b)
        }
        boolDirty = nextDirty
        numBoolVars = newCount
        if (varStamp.size < newCount) {
            varStamp = IntArray(maxOf(newCount, varStamp.size * 2))
            varStampGen = 0
        }
    }

    internal fun shrinkBoolVars(targetCount: Int) {
        if (targetCount >= numBoolVars) return
        boolSlots = boolSlots.copyOf(targetCount)
        boolDegrees = boolDegrees.copyOf(targetCount)
        val nextDirty = Bits(targetCount)
        for (b in 0 until targetCount) {
            if (boolDirty[b]) nextDirty.set(b)
        }
        boolDirty = nextDirty
        numBoolVars = targetCount
    }

    internal fun indexRow(slot: Int, row: MatrixRow) {
        val refs = row.refs
        for (k in refs.indices) {
            val ref = refs[k]
            when {
                Term.isBool(ref) -> addSlot(boolSlots, boolDegrees, Lit.variable(Term.lit(ref)), slot)
                Term.isInt(ref) -> addSlot(intSlots, intDegrees, Term.intVar(ref), slot)
                else -> addSlot(realSlots, realDegrees, Term.realVar(ref), slot)
            }
        }
        val act = row.activator
        if (act != LinearRow.ALWAYS && !row.containsBoolTerm(act)) {
            addSlot(boolSlots, boolDegrees, act, slot)
        }
    }

    internal fun unindexRow(row: MatrixRow) {
        val refs = row.refs
        for (k in refs.indices) {
            val ref = refs[k]
            when {
                Term.isBool(ref) -> boolDegrees[Lit.variable(Term.lit(ref))]--
                Term.isInt(ref) -> intDegrees[Term.intVar(ref)]--
                else -> realDegrees[Term.realVar(ref)]--
            }
        }
        val act = row.activator
        if (act != LinearRow.ALWAYS && !row.containsBoolTerm(act)) {
            boolDegrees[act]--
        }
    }

    internal fun restoreTombstonedRow(row: MatrixRow) {
        val refs = row.refs
        for (k in refs.indices) {
            val ref = refs[k]
            when {
                Term.isBool(ref) -> boolDegrees[Lit.variable(Term.lit(ref))]++
                Term.isInt(ref) -> intDegrees[Term.intVar(ref)]++
                else -> realDegrees[Term.realVar(ref)]++
            }
        }
        val act = row.activator
        if (act != LinearRow.ALWAYS && !row.containsBoolTerm(act)) {
            boolDegrees[act]++
        }
    }

    internal fun rollbackAddedRow(slot: Int, row: MatrixRow) {
        val refs = row.refs
        for (k in refs.indices) {
            val ref = refs[k]
            when {
                Term.isBool(ref) -> removeSlotHard(boolSlots, boolDegrees, Lit.variable(Term.lit(ref)), slot)
                Term.isInt(ref) -> removeSlotHard(intSlots, intDegrees, Term.intVar(ref), slot)
                else -> removeSlotHard(realSlots, realDegrees, Term.realVar(ref), slot)
            }
        }
        val act = row.activator
        if (act != LinearRow.ALWAYS && !row.containsBoolTerm(act)) {
            removeSlotHard(boolSlots, boolDegrees, act, slot)
        }
    }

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
                    if (!Term.isBool(oldRef) || Lit.variable(Term.lit(oldRef)) != newRow.activator) {
                        removeTermOnEdit(oldRef, slot)
                    }
                    i++
                }
                else -> {
                    if (!Term.isBool(newRef) || Lit.variable(Term.lit(newRef)) != oldRow.activator) {
                        addTermOnEdit(newRef, slot)
                    }
                    j++
                }
            }
        }
        while (i < oldRefs.size) {
            val oldRef = oldRefs[i++]
            if (!Term.isBool(oldRef) || Lit.variable(Term.lit(oldRef)) != newRow.activator) {
                removeTermOnEdit(oldRef, slot)
            }
        }
        while (j < newRefs.size) {
            val newRef = newRefs[j++]
            if (!Term.isBool(newRef) || Lit.variable(Term.lit(newRef)) != oldRow.activator) {
                addTermOnEdit(newRef, slot)
            }
        }
        val oldAct = oldRow.activator
        val newAct = newRow.activator
        if (oldAct != newAct) {
            if (oldAct != LinearRow.ALWAYS && !oldRow.containsBoolTerm(oldAct) && !newRow.containsBoolTerm(oldAct)) {
                removeSlotOnEdit(boolSlots, boolDegrees, boolDirty, oldAct, slot)
            }
            if (newAct != LinearRow.ALWAYS && !newRow.containsBoolTerm(newAct) && !oldRow.containsBoolTerm(newAct)) {
                addSlot(boolSlots, boolDegrees, newAct, slot)
            }
        }
    }

    internal fun indexFactor(slot: Int, factor: Factor): Int {
        var count = 0
        val bools = factor.boolVars
        if (bools.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in bools) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    addSlot(boolSlots, boolDegrees, v, slot)
                    count++
                }
            }
        }
        val ints = factor.intVars
        if (ints.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in ints) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    addSlot(intSlots, intDegrees, v, slot)
                    count++
                }
            }
        }
        val reals = factor.variables.reals
        if (reals.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (r in reals) {
                if (varStamp[r] != stamp) {
                    varStamp[r] = stamp
                    addSlot(realSlots, realDegrees, r, slot)
                    count++
                }
            }
        }
        return count
    }

    internal fun unindexFactor(factor: Factor): Int = adjustFactorDegrees(factor, -1)

    internal fun restoreTombstonedFactor(factor: Factor): Int = adjustFactorDegrees(factor, 1)

    internal fun updateFactor(slot: Int, oldFactor: Factor, newFactor: Factor): Int {
        var oldCount = 0
        val oldBools = oldFactor.boolVars
        if (oldBools.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in oldBools) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    removeSlotOnEdit(boolSlots, boolDegrees, boolDirty, v, slot)
                    oldCount++
                }
            }
        }
        val oldInts = oldFactor.intVars
        if (oldInts.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in oldInts) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    removeSlotOnEdit(intSlots, intDegrees, intDirty, v, slot)
                    oldCount++
                }
            }
        }
        val oldReals = oldFactor.variables.reals
        if (oldReals.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (r in oldReals) {
                if (varStamp[r] != stamp) {
                    varStamp[r] = stamp
                    removeSlotOnEdit(realSlots, realDegrees, realDirty, r, slot)
                    oldCount++
                }
            }
        }
        val newCount = indexFactor(slot, newFactor)
        return newCount - oldCount
    }

    internal fun rollbackAddedFactor(slot: Int, factor: Factor) {
        val bools = factor.boolVars
        if (bools.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in bools) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    removeSlotHard(boolSlots, boolDegrees, v, slot)
                }
            }
        }
        val ints = factor.intVars
        if (ints.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in ints) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    removeSlotHard(intSlots, intDegrees, v, slot)
                }
            }
        }
        val reals = factor.variables.reals
        if (reals.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (r in reals) {
                if (varStamp[r] != stamp) {
                    varStamp[r] = stamp
                    removeSlotHard(realSlots, realDegrees, r, slot)
                }
            }
        }
    }

    private fun adjustFactorDegrees(factor: Factor, delta: Int): Int {
        var count = 0
        val bools = factor.boolVars
        if (bools.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in bools) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    boolDegrees[v] += delta
                    count++
                }
            }
        }
        val ints = factor.intVars
        if (ints.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (v in ints) {
                if (varStamp[v] != stamp) {
                    varStamp[v] = stamp
                    intDegrees[v] += delta
                    count++
                }
            }
        }
        val reals = factor.variables.reals
        if (reals.isNotEmpty()) {
            val stamp = nextVarStamp()
            for (r in reals) {
                if (varStamp[r] != stamp) {
                    varStamp[r] = stamp
                    realDegrees[r] += delta
                    count++
                }
            }
        }
        return count
    }

    internal fun liveBoolSlots(v: Int, matrix: PresolveMatrix, control: ExecutionControl): IntArray =
        collectLiveSlots(boolSlots[v], boolDirty, v, matrix, control) { slot ->
            matrix.slotMentionsBool(slot, v)
        }

    internal fun liveIntSlots(v: Int, matrix: PresolveMatrix, control: ExecutionControl): IntArray =
        collectLiveSlots(intSlots[v], intDirty, v, matrix, control) { slot ->
            matrix.slotMentionsInt(slot, v)
        }

    internal fun liveRealSlots(r: Int, matrix: PresolveMatrix, control: ExecutionControl): IntArray =
        collectLiveSlots(realSlots[r], realDirty, r, matrix, control) { slot ->
            matrix.slotMentionsReal(slot, r)
        }

    internal inline fun forEachBoolSlot(
        v: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean {
        val list = boolSlots[v] ?: return true
        if (boolDirty[v]) {
            compact(list, matrix) { slot -> matrix.slotMentionsBool(slot, v) }
            boolDirty.clear(v)
        }
        return iterateList(list, matrix, control, action)
    }

    internal inline fun forEachIntSlot(
        v: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean {
        val list = intSlots[v] ?: return true
        if (intDirty[v]) {
            compact(list, matrix) { slot -> matrix.slotMentionsInt(slot, v) }
            intDirty.clear(v)
        }
        return iterateList(list, matrix, control, action)
    }

    internal inline fun forEachRealSlot(
        r: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean {
        val list = realSlots[r] ?: return true
        if (realDirty[r]) {
            compact(list, matrix) { slot -> matrix.slotMentionsReal(slot, r) }
            realDirty.clear(r)
        }
        return iterateList(list, matrix, control, action)
    }

    private inline fun collectLiveSlots(
        list: IntArrayList?,
        dirty: Bits,
        variable: Int,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        mentions: (Int) -> Boolean,
    ): IntArray {
        if (list == null || list.size == 0) return EMPTY_SLOTS
        if (dirty[variable]) {
            compact(list, matrix, mentions)
            dirty.clear(variable)
        }
        val out = IntArrayList(list.size)
        control.charge(1L)
        for (i in 0 until list.size) {
            control.charge(1L)
            val slot = list[i]
            if (matrix.isLive(slot)) out.add(slot)
        }
        return out.toIntArray()
    }

    private inline fun iterateList(
        list: IntArrayList,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        action: (Int) -> Boolean,
    ): Boolean {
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

    private inline fun compact(list: IntArrayList, matrix: PresolveMatrix, mentions: (Int) -> Boolean) {
        val stamp = nextSlotStamp(matrix.slotCount)
        var write = 0
        for (read in 0 until list.size) {
            val slot = list[read]
            if (slot < matrix.slotCount && matrix.isLive(slot) && slotStamp[slot] != stamp && mentions(slot)) {
                slotStamp[slot] = stamp
                list[write++] = slot
            }
        }
        list.truncateTo(write)
    }

    private fun addTermOnEdit(ref: Int, slot: Int) {
        when {
            Term.isBool(ref) -> addSlot(boolSlots, boolDegrees, Lit.variable(Term.lit(ref)), slot)
            Term.isInt(ref) -> addSlot(intSlots, intDegrees, Term.intVar(ref), slot)
            else -> addSlot(realSlots, realDegrees, Term.realVar(ref), slot)
        }
    }

    private fun removeTermOnEdit(ref: Int, slot: Int) {
        when {
            Term.isBool(ref) -> removeSlotOnEdit(boolSlots, boolDegrees, boolDirty, Lit.variable(Term.lit(ref)), slot)
            Term.isInt(ref) -> removeSlotOnEdit(intSlots, intDegrees, intDirty, Term.intVar(ref), slot)
            else -> removeSlotOnEdit(realSlots, realDegrees, realDirty, Term.realVar(ref), slot)
        }
    }

    private fun addSlot(lists: Array<IntArrayList?>, degrees: IntArray, variable: Int, slot: Int) {
        val list = lists[variable] ?: IntArrayList(4).also { lists[variable] = it }
        list.add(slot)
        degrees[variable]++
    }

    private fun removeSlotOnEdit(
        lists: Array<IntArrayList?>,
        degrees: IntArray,
        dirty: Bits,
        variable: Int,
        slot: Int,
    ) {
        degrees[variable]--
        val list = lists[variable] ?: return
        if (list.size <= EAGER_REMOVE_LIMIT) {
            list.removeValueSwap(slot)
        } else {
            dirty.set(variable)
        }
    }

    private fun removeSlotHard(lists: Array<IntArrayList?>, degrees: IntArray, variable: Int, slot: Int) {
        degrees[variable]--
        lists[variable]?.removeValueSwap(slot)
    }

    private fun nextVarStamp(): Int {
        var next = varStampGen + 1
        if (next == Int.MAX_VALUE) {
            varStamp.fill(0)
            next = 1
        }
        varStampGen = next
        return next
    }

    private fun nextSlotStamp(slotCount: Int): Int {
        if (slotStamp.size < slotCount) {
            slotStamp = IntArray(maxOf(slotCount, slotStamp.size * 2))
            slotStampGen = 0
        }
        var next = slotStampGen + 1
        if (next == Int.MAX_VALUE) {
            slotStamp.fill(0)
            next = 1
        }
        slotStampGen = next
        return next
    }

    companion object {
        private val EMPTY_SLOTS = IntArray(0)
    }
}
