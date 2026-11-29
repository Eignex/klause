package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntHashSet

// The inclusive end equals the linked variable plus [cellOffset]. Both rows are unconditional.
internal class DiffnEnd(
    val variable: Int,
    val cellOffset: Long,
    val sumFactor: Int,
    val offsetFactor: Int = -1,
)

internal class DiffnEnds(val x: Array<DiffnEnd?>, val y: Array<DiffnEnd?>)

internal class DiffnEndIndex {
    private class Sum(val end: Int, val offset: Long, val factor: Int)
    private class Offset(val basis: Int, val offset: Long, val factor: Int)

    private val origins = IntHashSet()
    private val dimensions = IntHashSet()
    private val sums = HashMap<Long, Sum>()
    private val offsets = HashMap<Int, MutableList<Offset>>()

    fun addRectangles(factor: Diffn) {
        for (origin in factor.xs) origins.add(origin)
        for (origin in factor.ys) origins.add(origin)
        factor.widthVars?.let { for (dimension in it) dimensions.add(dimension) }
        factor.heightVars?.let { for (dimension in it) dimensions.add(dimension) }
    }

    fun addRow(factorId: Int, row: Linear) {
        val vars = row.vars
        if (row.op != LinearOp.EQ || row.boolVars.isNotEmpty() || vars.size !in 2..3) return
        val constants = row.integerConstants ?: return
        val coeffs = constants.coefficients
        if (vars.indices.any { coeffs.at(it) != 1L && coeffs.at(it) != -1L }) return
        val a = coeffs.at(0)
        val b = coeffs.at(1)
        if (vars.size == 2) {
            if (a == b) return
            addOffset(vars[0], vars[1], a, constants.bound, factorId)
            addOffset(vars[1], vars[0], b, constants.bound, factorId)
        } else {
            val c = coeffs.at(2)
            val endSlot = when {
                a == b && a != c -> 2
                a == c && a != b -> 1
                b == c && b != a -> 0
                else -> return
            }
            val end = vars[endSlot]
            if (end in origins) return
            val first = (endSlot + 1) % 3
            val second = (endSlot + 2) % 3
            if (vars[first] !in origins && vars[second] !in origins) return
            val offset = signedOffset(coeffs.at(first), constants.bound) ?: return
            sums.getOrPut(key(vars[first], vars[second])) { Sum(end, offset, factorId) }
        }
    }

    private fun addOffset(variable: Int, basis: Int, sign: Long, bound: Long, factorId: Int) {
        if (variable !in dimensions) return
        val offset = signedOffset(sign, bound) ?: return
        offsets.getOrPut(variable) { ArrayList() }.add(Offset(basis, offset, factorId))
    }

    fun links(factor: Diffn): DiffnEnds? {
        val x = Array(factor.n) { i -> factor.widthVars?.let { link(factor.xs[i], it[i]) } }
        val y = Array(factor.n) { i -> factor.heightVars?.let { link(factor.ys[i], it[i]) } }
        return if (x.any { it != null } || y.any { it != null }) DiffnEnds(x, y) else null
    }

    private fun link(origin: Int, dimension: Int): DiffnEnd? {
        val direct = sums[key(origin, dimension)]
        if (direct != null && direct.offset != Long.MIN_VALUE) {
            return DiffnEnd(direct.end, direct.offset - 1L, direct.factor)
        }
        for (alias in offsets[dimension].orEmpty()) {
            val sum = sums[key(origin, alias.basis)] ?: continue
            val offset = sum.offset + alias.offset
            val overflow = (sum.offset xor offset) and (alias.offset xor offset) < 0L
            if (!overflow && offset != Long.MIN_VALUE) {
                return DiffnEnd(sum.end, offset - 1L, sum.factor, alias.factor)
            }
        }
        return null
    }

    private fun key(a: Int, b: Int): Long = (minOf(a, b).toLong() shl 32) or maxOf(a, b).toLong()

    private fun signedOffset(sign: Long, bound: Long): Long? =
        if (sign == 1L) bound else if (bound == Long.MIN_VALUE) null else -bound
}
