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
        boolUses?.let { uses -> for (v in factor.boolVars) uses[v]-- }
    }

    fun reseed() {
        intRows.forEach { it?.clear() }
        denseInt = null
        boolUses = null
        recordLiveRows()
    }

    private fun recordLiveRows() {
        for (i in factors.indices) factors[i]?.let { addIntRow(i, it) }
    }

    private fun addIntRow(id: Int, factor: Factor) {
        for (v in factor.intVars) (intRows[v] ?: IntArrayList(0).also { intRows[v] = it }).add(id)
    }

    inline fun forEachIntReader(v: Int, action: (Factor) -> Unit) =
        forEachIntReader(v, {}) { _, factor -> action(factor) }

    inline fun forEachIntReader(v: Int, visit: () -> Unit, action: (Int, Factor) -> Unit) {
        val rows = intRows[v] ?: return
        for (k in 0 until rows.size) {
            visit()
            val id = rows[k]
            val factor = factors[id] ?: continue
            action(id, factor)
        }
    }

    // The returned counts are borrowed for one pass. Factor changes maintain them in place.
    fun booleanUses(): IntArray = boolUses ?: booleanFactorUses(numBoolVars, factors).also { boolUses = it }

    // Dense indices match the pass input's factor order. Keep the view through domain-only changes.
    fun denseIntegers(liveIds: IntArray): SharedIntOccurrence {
        denseInt?.let { return it }
        val denseOf = IntArray(factors.size) { -1 }
        for (dense in liveIds.indices) denseOf[liveIds[dense]] = dense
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
