package com.eignex.klause.solver.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lowering.powerBounds
import com.eignex.klause.lowering.productBounds
import com.eignex.klause.lp.OpenIntBounds
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.IntervalBounds
import com.eignex.klause.util.rows.propagateRow
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList

// An open product can feed another product through an affine operand. Revisit only the
// readers of newly closed sides. Each side fires at most once, even in a cyclic system.
internal fun Problem.closeIntegerDefinitions(
    bounds: Array<OpenIntBounds>,
    rows: List<Linear>,
    cancellation: ExecutionControl,
) {
    ScanMeter(cancellation).use { scan ->
        var definitions: OpenIntegerDefinitions? = null
        for (factor in factors) {
            if (!scan.visit(1)) return
            val result = when (factor) {
                is Product -> if (factor.isInteger) factor.result else continue
                is Power -> (factor.result as? Power.Coordinate.Integer)?.id?.index ?: continue
                else -> continue
            }
            if (bounds[result].lo != null && bounds[result].hi != null) continue
            if (definitions == null) definitions = OpenIntegerDefinitions(bounds, scan)
            definitions.add(factor, factor.intVars)
        }
        definitions?.run(rows)
    }
}

private class OpenIntegerDefinitions(
    private val bounds: Array<OpenIntBounds>,
    private val scan: ScanMeter,
) : IntervalBounds {
    private val readers = arrayOfNulls<IntArrayList>(bounds.size)
    private val relations = ArrayList<Factor>()
    private val queue = IntArrayDeque()
    private val queued = DynamicBits()
    override var crossed = false
        private set

    fun add(factor: Factor, variables: IntArray) {
        val index = relations.size
        relations.add(factor)
        queued.add(factor !is Linear)
        if (factor !is Linear) queue.addLast(index)
        for (id in variables) {
            if (!scan.visit(1)) return
            if (loOpen(id) || hiOpen(id)) {
                (readers[id] ?: IntArrayList().also { readers[id] = it }).add(index)
            }
        }
    }

    fun run(rows: List<Linear>) {
        for (row in rows) {
            if (!scan.visit(1)) return
            if (row.op == LinearOp.EQ || row.op == LinearOp.LE) add(row, row.vars)
        }
        while (queue.isNotEmpty() && !crossed && scan.visit(1)) {
            val index = queue.removeFirst()
            queued.clear(index)
            when (val factor = relations[index]) {
                is Linear -> {
                    val constants = factor.integerConstants ?: continue
                    val coeffs = constants.coeffs
                    propagateRow(coeffs, factor.vars, constants.bound, 1L, this) { scan.visit(1) }
                    if (factor.op == LinearOp.EQ && !crossed) {
                        propagateRow(coeffs, factor.vars, constants.bound, -1L, this) { scan.visit(1) }
                    }
                }
                is Product -> {
                    val left = bounds[factor.a]
                    val right = bounds[factor.b]
                    val range = productBounds(left.lo ?: continue, left.hi ?: continue,
                        right.lo ?: continue, right.hi ?: continue) ?: continue
                    close(factor.result, range)
                }
                is Power -> {
                    val base = bounds[(factor.base as Power.Coordinate.Integer).id.index]
                    val range = powerBounds(base.lo ?: continue, base.hi ?: continue, factor.exponent) ?: continue
                    close((factor.result as Power.Coordinate.Integer).id.index, range)
                }
            }
        }
    }

    private fun close(id: Int, range: LongRange) {
        setLo(id, range.first)
        if (!crossed) setHi(id, range.last)
    }

    override fun loOpen(i: Int) = bounds[i].lo == null
    override fun hiOpen(i: Int) = bounds[i].hi == null
    override fun loVal(i: Int) = checkNotNull(bounds[i].lo)
    override fun hiVal(i: Int) = checkNotNull(bounds[i].hi)

    override fun setLo(i: Int, v: Long) {
        if (loOpen(i)) update(i, OpenIntBounds(v, bounds[i].hi))
    }

    override fun setHi(i: Int, v: Long) {
        if (hiOpen(i)) update(i, OpenIntBounds(bounds[i].lo, v))
    }

    private fun update(id: Int, value: OpenIntBounds) {
        bounds[id] = value
        val lo = value.lo
        val hi = value.hi
        crossed = lo != null && hi != null && lo > hi
        readers[id]?.forEach {
            if (!scan.visit(1)) return
            if (!queued[it]) {
                queue.addLast(it)
                queued.set(it)
            }
        }
    }
}
