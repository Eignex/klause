package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.saturatedAdd

// An unconditional proof of an inclusive end bound. A negative variable denotes a constant.
internal class DiffnEnd(
    val variable: Int,
    val cellOffset: Long,
    val sumFactor: Int,
    val offsetFactor: Int = -1,
) {
    inline fun cell(lower: (Int) -> Long): Long =
        if (variable < 0) cellOffset else saturatedAdd(lower(variable), cellOffset)
}

internal class DiffnEndBounds(val linked: DiffnEnd?, val floor: DiffnEnd?) {
    inline fun strongest(lower: (Int) -> Long): DiffnEnd? {
        if (floor == null) return linked
        return if (linked != null && linked.cell(lower) > floor.cellOffset) linked else floor
    }
}

internal class DiffnEnds(val x: Array<DiffnEndBounds?>, val y: Array<DiffnEndBounds?>)

internal class DiffnEndIndex {
    private class Sum(val end: Int, val offset: Long, val factor: Int)
    private class Offset(val basis: Int, val offset: Long, val factor: Int)
    private class Floor(val exclusive: Long, val factor: Int)

    private val origins = IntHashSet()
    private val dimensions = IntHashSet()
    private val sums = HashMap<Long, Sum>()
    private val offsets = HashMap<Int, MutableList<Offset>>()
    private val floors = HashMap<Long, Floor>()

    fun addRectangles(factor: Diffn) {
        for (origin in factor.xs) origins.add(origin)
        for (origin in factor.ys) origins.add(origin)
        factor.widthVars?.let { for (dimension in it) dimensions.add(dimension) }
        factor.heightVars?.let { for (dimension in it) dimensions.add(dimension) }
    }

    fun addRow(factorId: Int, row: Linear) {
        val vars = row.vars
        if (row.boolVars.isNotEmpty() || vars.size !in 2..3) return
        if (row.op != LinearOp.EQ && (row.op != LinearOp.LE || vars.size != 2)) return
        val constants = row.integerConstants ?: return
        val coeffs = constants.coefficients
        if (vars.indices.any { coeffs.at(it) != 1L && coeffs.at(it) != -1L }) return
        val a = coeffs.at(0)
        val b = coeffs.at(1)
        if (vars.size == 2) {
            if (a == b && (row.op == LinearOp.EQ || a == -1L)) {
                addFloor(vars[0], vars[1], a, constants.bound, factorId)
            } else if (a != b && row.op == LinearOp.EQ) {
                addOffset(vars[0], vars[1], a, constants.bound, factorId)
                addOffset(vars[1], vars[0], b, constants.bound, factorId)
            }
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

    private fun addFloor(a: Int, b: Int, sign: Long, bound: Long, factorId: Int) {
        if (a !in origins && b !in origins) return
        val exclusive = signedOffset(sign, bound) ?: return
        val key = key(a, b)
        val old = floors[key]
        if (old == null || exclusive > old.exclusive) floors[key] = Floor(exclusive, factorId)
    }

    private fun addOffset(variable: Int, basis: Int, sign: Long, bound: Long, factorId: Int) {
        if (variable !in dimensions) return
        val offset = signedOffset(sign, bound) ?: return
        offsets.getOrPut(variable) { ArrayList() }.add(Offset(basis, offset, factorId))
    }

    fun links(factor: Diffn): DiffnEnds? {
        val x = Array(factor.n) { i -> factor.widthVars?.let { bounds(factor.xs[i], it[i]) } }
        val y = Array(factor.n) { i -> factor.heightVars?.let { bounds(factor.ys[i], it[i]) } }
        return if (x.any { it != null } || y.any { it != null }) DiffnEnds(x, y) else null
    }

    private fun bounds(origin: Int, dimension: Int): DiffnEndBounds? {
        val linked = link(origin, dimension)
        val floor = floor(origin, dimension)
        return if (linked != null || floor != null) DiffnEndBounds(linked, floor) else null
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

    private fun floor(origin: Int, dimension: Int): DiffnEnd? {
        val direct = floors[key(origin, dimension)]
        var best = if (direct == null || direct.exclusive == Long.MIN_VALUE) null
        else DiffnEnd(-1, direct.exclusive - 1L, direct.factor)
        for (alias in offsets[dimension].orEmpty()) {
            val floor = floors[key(origin, alias.basis)] ?: continue
            val exclusive = floor.exclusive + alias.offset
            val overflow = (floor.exclusive xor exclusive) and (alias.offset xor exclusive) < 0L
            if (!overflow && exclusive != Long.MIN_VALUE && (best == null || exclusive - 1L > best.cellOffset)) {
                best = DiffnEnd(-1, exclusive - 1L, floor.factor, alias.factor)
            }
        }
        return best
    }

    private fun key(a: Int, b: Int): Long = (minOf(a, b).toLong() shl 32) or maxOf(a, b).toLong()

    private fun signedOffset(sign: Long, bound: Long): Long? =
        if (sign == 1L) bound else if (bound == Long.MIN_VALUE) null else -bound
}
