package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.ValuePrecede
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.intdomain.runBounds

internal fun MutableList<Factor>.postValuePrecedence(vars: IntArray, values: LongArray) {
    if (vars.isEmpty()) return
    for (i in 1 until values.size) add(ValuePrecede(values[i - 1], values[i], vars))
}

// Using the kth value requires k distinct positions. The remaining values in the
// sorted union are forbidden, even when the sequence contains just one variable.
internal fun MutableList<Factor>.postValuePrecedence(vars: IntArray, domains: List<IntDomain>) {
    if (vars.isEmpty()) return
    val runs = ArrayList<LongRange>()
    for (v in vars) {
        val bounds = domains[v].runBounds()
        for (i in bounds.indices step 2) runs.add(bounds[i]..bounds[i + 1])
    }
    runs.sortBy { it.first }
    val prefix = LongArray(vars.size)
    var size = 0
    for (run in runs) {
        if (size == prefix.size) break
        val last = if (size == 0) null else prefix[size - 1]
        if (last != null && run.last <= last) continue
        val first = if (last == null || run.first > last) run.first else last + 1
        for (value in first..run.last) {
            prefix[size++] = value
            if (size == prefix.size) break
        }
    }
    postValuePrecedence(vars, prefix.copyOf(size))
    val largest = prefix[size - 1]
    for (v in vars) {
        if (domains[v].max > largest) add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.LE, largest))
    }
}
