package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.difference.DifferenceExtentLink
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
    private class Sum(val first: Int, val second: Int, val end: Int, val offset: Long, val factor: Int)
    private class Offset(val basis: Int, val offset: Long, val factor: Int)
    private class Floor(val exclusive: Long, val factor: Int)

    private val origins = IntHashSet()
    private val dimensions = IntHashSet()
    private val sums = HashMap<Long, Sum>()
    private val offsets = HashMap<Int, MutableList<Offset>>()
    private val floors = HashMap<Long, Floor>()

    inline fun addRectangles(factor: Diffn, step: () -> Unit = {}) {
        val widths = factor.widthVars
        val heights = factor.heightVars
        for (i in 0 until factor.n) {
            step()
            origins.add(factor.xs[i])
            origins.add(factor.ys[i])
            if (widths != null) dimensions.add(widths[i])
            if (heights != null) dimensions.add(heights[i])
        }
    }

    fun addRow(factorId: Int, row: Linear) {
        val vars = row.vars
        if (vars.size == 3) {
            val sum = readSum(factorId, row) ?: return
            if (sum.end in origins || (sum.first !in origins && sum.second !in origins)) return
            sums.getOrPut(key(sum.first, sum.second)) { sum }
            return
        }
        if (vars.size != 2 || row.boolVars.isNotEmpty()) return
        if (row.op != LinearOp.EQ && row.op != LinearOp.LE) return
        val constants = row.integerConstants ?: return
        val coeffs = constants.coefficients
        val a = coeffs.at(0)
        val b = coeffs.at(1)
        if (!unit(a) || !unit(b)) return
        if (a == b && (row.op == LinearOp.EQ || a == -1L)) {
            addFloor(vars[0], vars[1], a, constants.bound, factorId)
        } else if (a != b && row.op == LinearOp.EQ) {
            addOffset(vars[0], vars[1], a, constants.bound, factorId)
            addOffset(vars[1], vars[0], b, constants.bound, factorId)
        }
    }

    // The same path bounds every column defined by the admitted endpoints, including separate
    // dimensions used in arithmetic constraints. Additional columns need no additional graph head.
    fun prepareExtentAliases(
        problem: Problem,
        extents: MutableSet<DifferenceExtentLink>,
    ): Sequence<Unit> = sequence {
        if (extents.isEmpty()) return@sequence
        val dimensionsByEndpoints = HashMap<Long, IntHashSet>()
        for ((i, extent) in extents.withIndex()) {
            dimensionsByEndpoints.getOrPut(orderedPair(extent.origin, extent.finish)) { IntHashSet() }
                .add(extent.dimension)
            if ((i + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        for ((id, factor) in problem.factors.withIndex()) {
            val sum = (factor as? Linear)?.let { readSum(id, it) }
            if (sum != null) {
                val first = dimensionsByEndpoints[orderedPair(sum.first, sum.end)]
                val second = dimensionsByEndpoints[orderedPair(sum.second, sum.end)]
                if (first?.add(sum.second) == true) {
                    extents.add(DifferenceExtentLink(sum.first, sum.end, sum.second, sum.offset, sum.factor, -1))
                }
                if (second?.add(sum.first) == true) {
                    extents.add(DifferenceExtentLink(sum.second, sum.end, sum.first, sum.offset, sum.factor, -1))
                }
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }

    private fun readSum(factorId: Int, row: Linear): Sum? {
        val vars = row.vars
        if (vars.size != 3 || row.op != LinearOp.EQ || row.boolVars.isNotEmpty()) return null
        val constants = row.integerConstants ?: return null
        val coeffs = constants.coefficients
        val a = coeffs.at(0)
        val b = coeffs.at(1)
        val c = coeffs.at(2)
        if (!unit(a) || !unit(b) || !unit(c)) return null
        val end = when {
            a == b && a != c -> 2
            a == c && a != b -> 1
            b == c && b != a -> 0
            else -> return null
        }
        val first = (end + 1) % 3
        val second = (end + 2) % 3
        val offset = signedOffset(coeffs.at(first), constants.bound) ?: return null
        return Sum(vars[first], vars[second], vars[end], offset, factorId)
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

    fun linkCandidates(origin: Int, dimension: Int): Sequence<DiffnEnd?> = sequence {
        val direct = directLink(origin, dimension)
        if (direct != null) {
            yield(direct)
            return@sequence
        }
        for (alias in offsets[dimension].orEmpty()) yield(aliasLink(origin, alias))
    }

    private fun directLink(origin: Int, dimension: Int): DiffnEnd? {
        val direct = sums[key(origin, dimension)]
        return if (direct != null && direct.offset != Long.MIN_VALUE) {
            DiffnEnd(direct.end, direct.offset - 1L, direct.factor)
        } else null
    }

    private fun link(origin: Int, dimension: Int): DiffnEnd? {
        directLink(origin, dimension)?.let { return it }
        for (alias in offsets[dimension].orEmpty()) {
            aliasLink(origin, alias)?.let { return it }
        }
        return null
    }

    private fun aliasLink(origin: Int, alias: Offset): DiffnEnd? {
        val sum = sums[key(origin, alias.basis)] ?: return null
        val offset = sum.offset + alias.offset
        val overflow = (sum.offset xor offset) and (alias.offset xor offset) < 0L
        return if (!overflow && offset != Long.MIN_VALUE) {
            DiffnEnd(sum.end, offset - 1L, sum.factor, alias.factor)
        } else null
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

    private fun key(a: Int, b: Int): Long = orderedPair(minOf(a, b), maxOf(a, b))

    private fun orderedPair(a: Int, b: Int): Long = (a.toLong() shl 32) or b.toLong()

    private fun unit(value: Long): Boolean = value == 1L || value == -1L

    private fun signedOffset(sign: Long, bound: Long): Long? =
        if (sign == 1L) bound else if (bound == Long.MIN_VALUE) null else -bound
}
