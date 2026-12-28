package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList

internal class ExtremumDefinition(val variable: Int, val factor: Factor, val outputIndex: Int)

internal fun extremumDefinitions(
    factors: Array<Factor>,
    numIntVars: Int,
    hints: IntArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<ExtremumDefinition> {
    if (cancellation()) return emptyList()
    val hinted = hintedColumns(hints, numIntVars, cancellation) ?: return emptyList()
    val known = BooleanArray(numIntVars)
    val extremeOutputs = BooleanArray(numIntVars)
    val needed = BooleanArray(numIntVars)
    val definitions = ArrayList<ExtremumDefinition>()
    for (f in factors) {
        if (cancellation.definitionStopped()) return emptyList()
        if (f !is ArrayMinMax || f.isReal || !hinted[f.result]) continue
        definitions.add(ExtremumDefinition(f.result, f, -1))
        known[f.result] = true
        extremeOutputs[f.result] = true
        for (v in f.xs) {
            if (cancellation.definitionStopped()) return emptyList()
            needed[v] = true
        }
    }
    if (definitions.isEmpty()) {
        // Clause-only inference accounts for three factor scans even with no integer hints.
        if (cancellation.accounting == null && !cancellation.workScheduled) return emptyList()
        repeat(2) {
            for (i in factors.indices) if (cancellation.definitionStopped()) return emptyList()
        }
        return emptyList()
    }
    val definitionKeys = arrayOfNulls<StructuralKey>(numIntVars)
    val used = BooleanArray(factors.size)
    val rows = AffineRows(factors, hinted, known, needed, cancellation)
    if (!rows.index()) return emptyList()
    while (true) {
        val i = rows.next()
        if (i < 0) break
        if (cancellation.definitionStopped()) return emptyList()
        val f = factors[i] as Linear
        val row = checkNotNull(f.integerConstants)
        val j = f.vars.indices.firstOrNull {
            if (cancellation.definitionStopped()) return emptyList()
            hinted[f.vars[it]] && !known[f.vars[it]] && (row.coeff(it) == 1L || row.coeff(it) == -1L)
        } ?: continue
        val output = f.vars[j]
        definitions.add(ExtremumDefinition(output, f, j))
        used[i] = true
        known[output] = true
        definitionKeys[output] = f.structuralKey()
        if (!rows.notifyKnown(output)) return emptyList()
        for (k in f.vars.indices) {
            if (cancellation.definitionStopped()) return emptyList()
            val v = f.vars[k]
            if (k == j || needed[v]) continue
            needed[v] = true
            if (!rows.notifyNeeded(v)) return emptyList()
        }
    }
    // Competing affine definers cannot assign a unique owner to an output.
    for (i in factors.indices) {
        if (cancellation.definitionStopped()) return emptyList()
        if (used[i]) continue
        val f = factors[i] as? Linear ?: continue
        if (!f.isPlainIntegerRow || f.op != LinearOp.EQ) continue
        val row = f.integerConstants ?: continue
        if (f.vars.size < 2) continue
        val candidates = f.vars.indices.filter {
            if (cancellation.definitionStopped()) return emptyList()
            known[f.vars[it]] && !extremeOutputs[f.vars[it]] && hinted[f.vars[it]] &&
                (row.coeff(it) == 1L || row.coeff(it) == -1L)
        }
        val j = candidates.singleOrNull() ?: run {
            val key = f.structuralKey()
            candidates.singleOrNull {
                if (cancellation.definitionStopped()) return emptyList()
                definitionKeys[f.vars[it]] == key
            }
        } ?: continue
        definitions.add(ExtremumDefinition(f.vars[j], f, j))
    }
    return if (cancellation()) emptyList() else definitions
}

// A row becomes eligible at most once. It needs one unknown hinted unit term and a connection
// to the cone, either a known term or a request for that sole output.
private class AffineRows(
    private val factors: Array<Factor>,
    private val hinted: BooleanArray,
    private val known: BooleanArray,
    private val needed: BooleanArray,
    private val cancellation: ExecutionControl,
) {
    private val readers = arrayOfNulls<IntArrayList>(known.size)
    private val remaining = IntArray(factors.size)
    private val scheduled = BooleanArray(factors.size)
    private var ready: IndexedMaxHeap? = null
    private var deferred: IndexedMaxHeap? = null
    private var cursor = -1

    fun index(): Boolean {
        for (i in factors.indices) {
            if (cancellation.definitionStopped()) return false
            val f = factors[i] as? Linear ?: continue
            if (!f.isPlainIntegerRow || f.op != LinearOp.EQ) continue
            val row = f.integerConstants ?: continue
            var connected = false
            for (j in f.vars.indices) {
                if (cancellation.definitionStopped()) return false
                val v = f.vars[j]
                if (known[v]) {
                    connected = true
                } else if (hinted[v]) {
                    val unit = row.coeff(j) == 1L || row.coeff(j) == -1L
                    if (unit) {
                        remaining[i]++
                        if (needed[v]) connected = true
                    }
                    // A non-unit term can connect a row but cannot own its output.
                    val list = readers[v] ?: IntArrayList().also { readers[v] = it }
                    list.add(if (unit) i else i.inv())
                }
            }
            if (connected) schedule(i)
        }
        return true
    }

    fun notifyKnown(v: Int): Boolean {
        val list = readers[v] ?: return true
        for (p in 0 until list.size) {
            if (cancellation.definitionStopped()) return false
            val entry = list[p]
            if (entry >= 0) remaining[entry]--
            schedule(if (entry >= 0) entry else entry.inv())
        }
        return true
    }

    fun notifyNeeded(v: Int): Boolean {
        if (known[v]) return true
        val list = readers[v] ?: return true
        for (p in 0 until list.size) {
            if (cancellation.definitionStopped()) return false
            if (list[p] >= 0) schedule(list[p])
        }
        return true
    }

    // Preserve factor order within each pass. Earlier rows must wait for the next pass because
    // competing equations can claim the same variable in different directions.
    private fun schedule(i: Int) {
        if (remaining[i] != 1 || scheduled[i]) return
        scheduled[i] = true
        val queue = if (i > cursor) {
            ready ?: IndexedMaxHeap(factors.size).also { ready = it }
        } else {
            deferred ?: IndexedMaxHeap(factors.size).also { deferred = it }
        }
        queue.insert(i, -i.toDouble())
    }

    fun next(): Int {
        if (ready == null || ready?.size == 0) {
            val empty = ready
            ready = deferred
            deferred = empty
        }
        cursor = ready?.extractMax() ?: -1
        return cursor
    }
}
