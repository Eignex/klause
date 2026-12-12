package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.util.collections.IntArrayList

// The session owns the stable slots. Integer lists keep insertion order, and a dropped slot is skipped.
internal class PresolveOccurrenceIndex(
    numIntVars: Int,
    private val numBoolVars: Int,
    private val factors: List<Factor?>,
) {
    private val intRows: Array<IntArrayList?> = arrayOfNulls(numIntVars)
    private var denseInt: SharedIntOccurrence? = null

    // A negative entry is a column whose live degree has not been requested.
    private var intUses: IntArray? = null
    private var boolUses: IntArray? = null

    init {
        recordLiveRows()
    }

    fun added(id: Int, factor: Factor) {
        addIntRow(id, factor)
        denseInt = null
        boolUses?.let { uses -> for (v in factor.boolVars) uses[v]++ }
    }

    fun dropped(factor: Factor) {
        denseInt = null
        intUses?.let { uses -> for (v in factor.intVars) if (uses[v] >= 0) uses[v]-- }
        boolUses?.let { uses -> for (v in factor.boolVars) uses[v]-- }
    }

    fun reseed() {
        intRows.forEach { it?.clear() }
        denseInt = null
        intUses = null
        boolUses = null
        recordLiveRows()
    }

    private fun recordLiveRows() {
        for (i in factors.indices) factors[i]?.let { addIntRow(i, it) }
    }

    private fun addIntRow(id: Int, factor: Factor) {
        val uses = intUses
        for (v in factor.intVars) {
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

    inline fun hasOneIntReader(v: Int, visit: () -> Unit): Boolean {
        denseInt?.let { return it.count(v) == 1 }
        val rows = intRows[v] ?: return false
        val uses = intUses ?: IntArray(intRows.size) { -1 }.also { intUses = it }
        val cached = uses[v]
        if (cached >= 0) return cached == 1
        var live = 0
        for (k in 0 until rows.size) {
            visit()
            if (factors[rows[k]] != null) live++
        }
        uses[v] = live
        return live == 1
    }

    // The returned counts are borrowed for one pass. Factor changes maintain them in place.
    fun booleanUses(): IntArray = boolUses ?: booleanFactorUses(numBoolVars, factors).also { boolUses = it }

    // Both the pass input and this dense view visit live slots in stable order.
    fun denseIntegers(): SharedIntOccurrence {
        denseInt?.let { return it }
        var next = 0
        val denseOf = IntArray(factors.size) { if (factors[it] == null) -1 else next++ }
        val offsets = IntArray(intRows.size + 1)
        for (v in intRows.indices) {
            var live = 0
            val rows = intRows[v]
            if (rows != null) for (k in 0 until rows.size) if (denseOf[rows[k]] >= 0) live++
            offsets[v + 1] = offsets[v] + live
        }
        val flat = IntArray(offsets.last())
        for (v in intRows.indices) {
            val rows = intRows[v] ?: continue
            var cursor = offsets[v]
            for (k in 0 until rows.size) {
                val dense = denseOf[rows[k]]
                if (dense >= 0) flat[cursor++] = dense
            }
        }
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
