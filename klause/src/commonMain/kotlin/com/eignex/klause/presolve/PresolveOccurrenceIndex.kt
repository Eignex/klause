package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The session owns the stable slots. Integer lists keep insertion order, and a dropped slot is skipped.
internal class PresolveOccurrenceIndex(
    numIntVars: Int,
    private val numBoolVars: Int,
    private val factors: List<Factor?>,
) {
    private val intRows: Array<IntArrayList?> = arrayOfNulls(numIntVars)
    private var denseInt: SharedIntOccurrence? = null
    private var boolUses: IntArray? = null

    // The slot changes only when its factor changes. Rebuilding the dense order preserves its classification.
    private var classifiedRows: MutableIntObjectMap<Linear?>? = null

    init {
        recordLiveRows()
    }

    fun added(id: Int, factor: Factor) {
        addIntRow(id, factor)
        denseInt = null
        boolUses?.let { uses -> for (v in factor.boolVars) uses[v]++ }
    }

    fun dropped(id: Int, factor: Factor) {
        denseInt = null
        boolUses?.let { uses -> for (v in factor.boolVars) uses[v]-- }
        classifiedRows?.remove(id)
    }

    fun reseed() {
        intRows.forEach { it?.clear() }
        denseInt = null
        boolUses = null
        classifiedRows = null
        recordLiveRows()
    }

    private fun recordLiveRows() {
        for (i in factors.indices) factors[i]?.let { addIntRow(i, it) }
    }

    private fun addIntRow(id: Int, factor: Factor) {
        for (v in factor.intVars) (intRows[v] ?: IntArrayList(0).also { intRows[v] = it }).add(id)
    }

    inline fun forEachIntReader(v: Int, action: (Factor) -> Unit) {
        val rows = intRows[v] ?: return
        for (k in 0 until rows.size) {
            val factor = factors[rows[k]] ?: continue
            action(factor)
        }
    }

    // The returned counts are borrowed for one pass. Factor changes maintain them in place.
    fun booleanUses(): IntArray = boolUses ?: booleanFactorUses(numBoolVars, factors).also { boolUses = it }

    // Dense indices match the pass input's factor order. Keep the view through domain-only changes.
    fun denseIntegers(liveIds: IntArray, liveFactors: Array<Factor>): SharedIntOccurrence {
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
        val classified = classifiedRows ?: MutableIntObjectMap<Linear?>().also { classifiedRows = it }
        return SharedIntOccurrence(offsets, flat, liveFactors) { dense, visit ->
            val id = liveIds[dense]
            val factor = liveFactors[dense]
            if (classified.containsKey(id)) {
                classified[id]
            } else {
                factor.equivalentLinear(visit)?.takeIf { it.integerConstants != null }.also {
                    if (factors.getOrNull(id) === factor) classified.put(id, it)
                }
            }
        }.also { denseInt = it }
    }
}

internal fun booleanFactorUses(numBoolVars: Int, factors: Iterable<Factor?>): IntArray {
    val uses = IntArray(numBoolVars)
    for (factor in factors) {
        if (factor != null) for (v in factor.boolVars) uses[v]++
    }
    return uses
}
