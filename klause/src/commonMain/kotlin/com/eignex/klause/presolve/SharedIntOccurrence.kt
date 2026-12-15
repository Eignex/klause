package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor

/**
 * Integer-variable occurrence index over a pass's live factor list in CSR layout: the factors mentioning
 * `v` are the dense indices `offsets(v) until offsets(v + 1)` of `flat`, ascending.
 */
class SharedIntOccurrence internal constructor(
    internal val offsets: IntArray,
    internal val flat: IntArray,
    private val sourceFactors: Array<Factor>,
    private val normalizedRowAt: ((Int, () -> Unit) -> Linear?)? = null,
) {
    private var integerRows: IndexedIntegerRows? = null

    internal fun retainedIntegerRows(factors: Array<Factor>): IndexedIntegerRows? =
        integerRows.takeIf { factors === sourceFactors }

    internal fun count(v: Int): Int = offsets[v + 1] - offsets[v]

    internal inline fun forEach(v: Int, action: (Int) -> Unit) {
        for (i in offsets[v] until offsets[v + 1]) action(flat[i])
    }

    internal fun ownsLayout(factors: Array<Factor>, numIntVars: Int): Boolean =
        sourceFactors === factors && offsets.size == numIntVars + 1

    internal fun matches(factors: Array<Factor>, numIntVars: Int, visit: () -> Unit): Boolean {
        if (offsets.size != numIntVars + 1 || factors.size != sourceFactors.size) return false
        if (factors === sourceFactors) return true
        for (i in factors.indices) {
            visit()
            if (factors[i] !== sourceFactors[i]) return false
        }
        return true
    }

    // Specialize each complete integer row once in the factor order captured by this index.
    internal fun integerRows(visit: () -> Unit): IndexedIntegerRows? = integerRows(null, visit)

    internal fun integerRows(normalized: Array<Linear?>?, visit: () -> Unit): IndexedIntegerRows? {
        integerRows?.let { return it }
        val rows = normalized ?: Array(sourceFactors.size) { id ->
            visit()
            if (normalizedRowAt == null) {
                sourceFactors[id].equivalentLinear(visit)?.takeIf { it.integerConstants != null }
            } else {
                normalizedRowAt(id, visit)
            }
        }
        val termAt = IntArray(flat.size)
        val cursor = offsets.copyOf()
        for (id in rows.indices) {
            val row = rows[id] ?: continue
            for (term in row.vars.indices) {
                visit()
                val v = row.vars[term]
                val end = offsets[v + 1]
                var at = cursor[v]
                while (at < end && flat[at] < id) {
                    visit()
                    at++
                }
                if (at == end || flat[at] != id) return null
                termAt[at] = term + 1
                cursor[v] = at + 1
            }
        }
        return IndexedIntegerRows(this, rows, termAt).also { integerRows = it }
    }

    internal companion object {
        fun build(factors: Array<Factor>, numIntVars: Int, visit: () -> Unit = {}): SharedIntOccurrence {
            val offsets = IntArray(numIntVars + 1)
            for (factor in factors) {
                visit()
                for (v in factor.intVars) {
                    visit()
                    offsets[v + 1]++
                }
            }
            for (v in 0 until numIntVars) {
                visit()
                offsets[v + 1] += offsets[v]
            }
            val cursor = offsets.copyOf()
            val flat = IntArray(offsets[numIntVars])
            for (id in factors.indices) {
                visit()
                for (v in factors[id].intVars) {
                    visit()
                    flat[cursor[v]++] = id
                }
            }
            return SharedIntOccurrence(offsets, flat, factors)
        }
    }
}

// Each occupied slot names a term in the retained row, so coefficient storage is shared with the factor.
internal class IndexedIntegerRows(
    private val occurrences: SharedIntOccurrence,
    val rows: Array<Linear?>,
    private val termAt: IntArray,
) {
    fun readerCount(v: Int): Int = occurrences.count(v)

    inline fun forEach(v: Int, visit: () -> Unit, action: (Int, Long) -> Unit) {
        for (at in occurrences.offsets[v] until occurrences.offsets[v + 1]) {
            visit()
            val term = termAt[at]
            if (term == 0) continue
            val id = occurrences.flat[at]
            val row = checkNotNull(rows[id]?.integerConstants)
            action(id, row.coeff(term - 1))
        }
    }
}
