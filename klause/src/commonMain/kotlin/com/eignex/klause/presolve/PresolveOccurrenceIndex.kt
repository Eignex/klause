package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList

// The session owns the stable slots. Integer lists keep insertion order, and a dropped slot is skipped.
internal class PresolveOccurrenceIndex(
    numIntVars: Int,
    private val numBoolVars: Int,
    private val factors: List<Factor?>,
    visit: (() -> Unit)? = null,
) {
    private val intRows: Array<IntArrayList?> = arrayOfNulls(numIntVars)
    private var denseInt: SharedIntOccurrence? = null

    // A negative entry is a column whose live degree has not been requested.
    private var intUses: IntArray? = null
    private var boolUses: IntArray? = null
    private var boolRows: BooleanPresolveReaders? = null

    init {
        recordLiveRows(visit)
    }

    fun added(id: Int, factor: Factor, visit: (() -> Unit)? = null) {
        addIntRow(id, factor, visit)
        boolRows?.added(id, factor, visit)
        denseInt = null
        boolUses?.let { uses ->
            for (v in factor.boolVars) {
                visit?.invoke()
                uses[v]++
            }
        }
    }

    fun dropped(factor: Factor, visit: (() -> Unit)? = null) {
        denseInt = null
        intUses?.let { uses ->
            for (v in factor.intVars) {
                visit?.invoke()
                if (uses[v] >= 0) uses[v]--
            }
        }
        boolUses?.let { uses ->
            for (v in factor.boolVars) {
                visit?.invoke()
                uses[v]--
            }
        }
    }

    fun reseed() {
        intRows.forEach { it?.clear() }
        denseInt = null
        intUses = null
        boolUses = null
        boolRows = null
        recordLiveRows()
    }

    private fun recordLiveRows(visit: (() -> Unit)? = null) {
        for (i in factors.indices) {
            visit?.invoke()
            factors[i]?.let { addIntRow(i, it, visit) }
        }
    }

    private fun addIntRow(id: Int, factor: Factor, visit: (() -> Unit)?) {
        val uses = intUses
        for (v in factor.intVars) {
            visit?.invoke()
            (intRows[v] ?: IntArrayList(0).also { intRows[v] = it }).add(id)
            if (uses != null && uses[v] >= 0) uses[v]++
        }
    }

    inline fun forEachIntReader(v: Int, action: (Factor) -> Unit) {
        val rows = intRows[v] ?: return
        for (k in 0 until rows.size) {
            val factor = factors[rows[k]] ?: continue
            action(factor)
        }
    }

    inline fun hasOneIntReader(v: Int, visit: (Long) -> Unit): Boolean {
        denseInt?.let { return it.count(v) == 1 }
        val rows = intRows[v] ?: return false
        val uses = intUses ?: run {
            visit(intRows.size.toLong())
            IntArray(intRows.size) { -1 }.also { intUses = it }
        }
        val cached = uses[v]
        if (cached >= 0) return cached == 1
        var live = 0
        for (k in 0 until rows.size) {
            visit(1L)
            if (factors[rows[k]] != null) live++
        }
        uses[v] = live
        return live == 1
    }

    // The returned counts are borrowed for one pass. Factor changes maintain them in place.
    fun booleanUses(): IntArray = checkNotNull(booleanUses(null))

    fun booleanUses(scan: ScanMeter?): IntArray? {
        boolUses?.let { return it }
        if (scan?.visit(numBoolVars.toLong()) == false) return null
        val uses = IntArray(numBoolVars)
        for (factor in factors) {
            if (scan?.visit(1L) == false) return null
            if (factor == null) continue
            for (v in factor.boolVars) {
                if (scan?.visit(1L) == false) return null
                uses[v]++
            }
        }
        if (scan?.check() == false) return null
        return uses.also { boolUses = it }
    }

    fun booleanReaders(): BooleanPresolveReaders? = boolRows

    fun newBooleanReaders(): BooleanPresolveReaders = BooleanPresolveReaders(factors, numBoolVars)

    fun retainBooleanReaders(readers: BooleanPresolveReaders) {
        boolRows = readers
    }

    // Both the pass input and this dense view visit live slots in stable order.
    fun denseIntegers(): SharedIntOccurrence = checkNotNull(denseIntegers(null))

    fun denseIntegers(scan: ScanMeter?): SharedIntOccurrence? {
        denseInt?.let { return it }
        if (scan?.visit(2L * factors.size + intRows.size + 1L) == false) return null
        var next = 0
        val denseOf = IntArray(factors.size)
        for (i in factors.indices) {
            if (scan?.visit(1L) == false) return null
            denseOf[i] = if (factors[i] == null) -1 else next++
        }
        val offsets = IntArray(intRows.size + 1)
        for (v in intRows.indices) {
            if (scan?.visit(1L) == false) return null
            var live = 0
            val rows = intRows[v]
            if (rows != null) for (k in 0 until rows.size) {
                if (scan?.visit(1L) == false) return null
                if (denseOf[rows[k]] >= 0) live++
            }
            offsets[v + 1] = offsets[v] + live
        }
        if (scan?.visit(offsets.last().toLong()) == false) return null
        val flat = IntArray(offsets.last())
        for (v in intRows.indices) {
            if (scan?.visit(1L) == false) return null
            val rows = intRows[v] ?: continue
            var cursor = offsets[v]
            for (k in 0 until rows.size) {
                if (scan?.visit(1L) == false) return null
                val dense = denseOf[rows[k]]
                if (dense >= 0) flat[cursor++] = dense
            }
        }
        if (scan?.check() == false) return null
        return SharedIntOccurrence(offsets, flat).also { denseInt = it }
    }
}

internal fun booleanFactorUses(numBoolVars: Int, factors: Iterable<Factor?>): IntArray {
    val uses = IntArray(numBoolVars)
    for (factor in factors) {
        if (factor != null) for (v in factor.boolVars) uses[v]++
    }
    return uses
}
