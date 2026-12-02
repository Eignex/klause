package com.eignex.klause.meta.alns

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.DiffnEndIndex
import com.eignex.klause.propagation.PROPAGATION_PREPARATION_BATCH_SIZE
import com.eignex.klause.solver.Sample
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal class DiffnOrientationPlan private constructor(
    private val source: BakedProblem,
    private val orders: List<Order>,
    private val pairs: List<PairOrders>,
) {
    private data class Order(val left: Int, val size: Int, val right: Int, val upper: Long) {
        fun slack(point: Sample): Long? {
            val leftValue = point.intValue(left)
            val extent = if (size < 0) leftValue else addExactOrNull(leftValue, point.intValue(size)) ?: return null
            val difference = subExactOrNull(extent, point.intValue(right)) ?: return null
            return subExactOrNull(upper, difference)
        }

        fun row(holds: Boolean): Linear {
            val op = if (holds) LinearOp.LE else LinearOp.GE
            val bound = if (holds) upper else upper + 1L
            return if (size < 0) {
                Linear(longArrayOf(1L, -1L), intArrayOf(left, right), op, bound)
            } else {
                Linear(longArrayOf(1L, 1L, -1L), intArrayOf(left, size, right), op, bound)
            }
        }
    }

    private data class Axis(val origin: Int, val size: Int, val fixed: Long, val end: DiffnEnd?) {
        fun before(other: Axis): Order? {
            val linked = end
            if (linked != null && linked.variable >= 0) {
                val exclusive = addExactOrNull(linked.cellOffset, 1L)
                val upper = exclusive?.let { subExactOrNull(0L, it) }
                if (upper != null && upper != Long.MAX_VALUE && linked.variable != other.origin) {
                    return Order(linked.variable, -1, other.origin, upper)
                }
            }
            if (size >= 0) return Order(origin, size, other.origin, 0L)
            val upper = subExactOrNull(0L, fixed) ?: return null
            if (upper == Long.MAX_VALUE || origin == other.origin) return null
            return Order(origin, -1, other.origin, upper)
        }
    }

    private data class Rectangle(val x: Axis, val y: Axis) {
        fun orders(other: Rectangle): List<Order>? {
            return listOf(
                x.before(other.x) ?: return null,
                other.x.before(x) ?: return null,
                y.before(other.y) ?: return null,
                other.y.before(y) ?: return null,
            )
        }
    }

    private data class PairOrders(
        val alternatives: List<Int>,
        val positiveSizes: List<Int>,
        val fixedPositive: Boolean,
    )

    internal data class Replacement(val previous: Int, val next: Int)

    internal class Neighborhood(val retained: Set<Int>, val replacements: List<Replacement>)

    fun neighborhood(center: Sample): OrientationCalculation<Neighborhood> = OrientationCalculation(sequence {
        val heldOrders = LinkedHashSet<Int>()
        val ranked = Array(4) { LinkedHashSet<Replacement>() }
        for (pair in pairs) {
            yield(null)
            if (!pair.fixedPositive || pair.positiveSizes.any { center.intValue(it) <= 0 }) continue
            val slack = pair.alternatives.map { orders[it].slack(center) }
            if (slack.any { it == null }) continue
            val held = slack.indices.singleOrNull { checkNotNull(slack[it]) >= 0 } ?: continue
            val prior = pair.alternatives[held]
            heldOrders.add(prior)
            for (alternative in slack.indices) {
                if (alternative == held) continue
                val next = pair.alternatives[alternative]
                val replacement = Replacement(prior, next)
                val axis = if (held / 2 == alternative / 2) 0 else 2
                val tight = if (slack[held] == 0L) 0 else 1
                ranked[axis + tight].add(replacement)
            }
        }
        val replacements = ArrayList<Replacement>()
        val seen = HashSet<Replacement>()
        for (bucket in ranked) for (entry in bucket) {
            yield(null)
            if (seen.add(entry)) replacements.add(entry)
        }
        if (replacements.isNotEmpty()) yield(Neighborhood(heldOrders, replacements))
    })

    fun extendedProblem(
        neighborhood: Neighborhood,
        replacement: Replacement,
        cutoff: Linear?,
    ): OrientationCalculation<BakedProblem> = OrientationCalculation(sequence {
        val extra = if (cutoff == null) 1 else 2
        if (neighborhood.retained.size > Int.MAX_VALUE - source.numFactors - extra) return@sequence
        val factors = arrayOfNulls<Factor>(source.numFactors + neighborhood.retained.size + extra)
        for ((index, factor) in source.factors.withIndex()) {
            if (index % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            factors[index] = factor
        }
        for ((index, order) in neighborhood.retained.withIndex()) {
            yield(null)
            factors[source.numFactors + index] = orders[order].row(holds = order != replacement.previous)
        }
        factors[source.numFactors + neighborhood.retained.size] = orders[replacement.next].row(holds = true)
        if (cutoff != null) factors[factors.lastIndex] = cutoff
        @Suppress("UNCHECKED_CAST")
        yield(BakedProblem.fromAugmentedRoot(
            source, source.numBoolVars, factors as Array<Factor>,
            source.impliedFactorMask?.copyOf(factors.size), source.intBounds,
        ))
    })

    companion object {
        fun build(problem: BakedProblem): OrientationCalculation<DiffnOrientationPlan> = OrientationCalculation(sequence {
            if (problem.numRealVars != 0) return@sequence
            val links = DiffnEndIndex()
            for ((id, factor) in problem.factors.withIndex()) {
                if (id % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                if (factor is Diffn) links.addRectangles(factor) { yield(null) }
            }
            for ((id, factor) in problem.factors.withIndex()) {
                if (id % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                if (factor is Linear) links.addRow(id, factor)
            }
            val unique = LinkedHashMap<Order, Int>()
            val pairs = LinkedHashSet<PairOrders>()
            for ((id, factor) in problem.factors.withIndex()) {
                if (id % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                if (factor !is Diffn || !factor.varSize) continue
                val widths = factor.widthVars
                val heights = factor.heightVars
                val rectangles = List(factor.n) { index ->
                    yield(null)
                    val xEnd = widths?.let { linkedEnd(links, factor.xs[index], it[index]) }
                    val yEnd = heights?.let { linkedEnd(links, factor.ys[index], it[index]) }
                    Rectangle(
                        axis(factor.xs, widths, factor.widths, xEnd, index),
                        axis(factor.ys, heights, factor.heights, yEnd, index),
                    )
                }
                for ((i, first) in rectangles.withIndex()) for (j in i + 1 until rectangles.size) {
                    yield(null)
                    val second = rectangles[j]
                    val orders = first.orders(second) ?: continue
                    if (orders.distinct().size != 4) continue
                    val sizes = listOf(first.x, first.y, second.x, second.y)
                    val positive = if (factor.nonStrict) sizes.mapNotNull { it.size.takeIf { size -> size >= 0 } } else emptyList()
                    val fixedPositive = !factor.nonStrict || sizes.none { it.size < 0 && it.fixed <= 0 }
                    val ids = orders.map { order ->
                        unique.getOrPut(order) { unique.size }
                    }
                    pairs.add(PairOrders(ids, positive, fixedPositive))
                }
            }
            if (pairs.isNotEmpty()) yield(DiffnOrientationPlan(problem, unique.keys.toList(), pairs.toList()))
        })

        private suspend fun SequenceScope<DiffnOrientationPlan?>.linkedEnd(
            index: DiffnEndIndex,
            origin: Int,
            dimension: Int,
        ): DiffnEnd? {
            for (end in index.linkCandidates(origin, dimension)) {
                yield(null)
                if (end != null) return end
            }
            return null
        }

        private fun axis(
            origins: IntArray,
            sizes: IntArray?,
            fixed: LongArray,
            linked: DiffnEnd?,
            index: Int,
        ): Axis = if (sizes == null) Axis(origins[index], -1, fixed[index], null)
            else Axis(origins[index], sizes[index], 0L, linked)
    }
}
