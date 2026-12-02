package com.eignex.klause.meta.alns

import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.FactorProjectionPreparation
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

        fun channel(id: Int): ReifiedLinear = if (size < 0) {
            ReifiedLinear(id, longArrayOf(1L, -1L), intArrayOf(left, right), LinearOp.LE, upper)
        } else {
            ReifiedLinear(id, longArrayOf(1L, 1L, -1L), intArrayOf(left, size, right), LinearOp.LE, upper)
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

    internal class Neighborhood(private val retained: List<Int>, val replacements: List<Replacement>) {
        fun scope(replacement: Replacement): OrientationCalculation<Assumptions> = OrientationCalculation(sequence {
            val pins = LinkedHashMap<Int, Boolean>(retained.size + 1)
            for (order in retained) {
                yield(null)
                pins[order] = order != replacement.previous
            }
            pins[replacement.next] = true
            yield(Assumptions(bools = pins))
        })
    }

    fun neighborhood(center: Sample): OrientationCalculation<Neighborhood> = OrientationCalculation(sequence {
        val retained = LinkedHashSet<Int>()
        val ranked = Array(4) { LinkedHashSet<Replacement>() }
        for (pair in pairs) {
            yield(null)
            if (!pair.fixedPositive || pair.positiveSizes.any { center.intValue(it) <= 0 }) continue
            val slack = pair.alternatives.map { orders[it - source.numBoolVars].slack(center) }
            if (slack.any { it == null }) continue
            val held = slack.indices.singleOrNull { checkNotNull(slack[it]) >= 0 } ?: continue
            val prior = pair.alternatives[held]
            retained.add(prior)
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
        if (replacements.isNotEmpty()) yield(Neighborhood(retained.toList(), replacements))
    })

    fun extendedProblem(): OrientationCalculation<BakedProblem> = OrientationCalculation(sequence {
        val channels = ArrayList<Factor>(orders.size)
        for ((index, order) in orders.withIndex()) {
            yield(null)
            channels.add(order.channel(source.numBoolVars + index))
        }
        yield(BakedProblem.fromAugmentedRoot(
            source, source.numBoolVars + orders.size, source.factors + channels,
            source.impliedFactorMask?.copyOf(source.factors.size + channels.size), source.intBounds,
        ))
    })

    companion object {
        fun build(problem: BakedProblem): OrientationCalculation<DiffnOrientationPlan> = OrientationCalculation(sequence {
            if (problem.numRealVars != 0) return@sequence
            val links = FactorProjectionPreparation(problem)
            for (ignored in links.prepareDiffnEndIndex()) yield(null)
            val unique = LinkedHashMap<Order, Int>()
            val pairs = LinkedHashSet<PairOrders>()
            for (factor in problem.factors) {
                yield(null)
                if (factor !is Diffn || !factor.varSize) continue
                val ends = links.diffnEnds(factor)
                val rectangles = List(factor.n) { index ->
                    yield(null)
                    Rectangle(
                        axis(factor.xs, factor.widthVars, factor.widths, ends?.x?.get(index)?.linked, index),
                        axis(factor.ys, factor.heightVars, factor.heights, ends?.y?.get(index)?.linked, index),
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
                        unique.getOrPut(order) { problem.numBoolVars + unique.size }
                    }
                    pairs.add(PairOrders(ids, positive, fixedPositive))
                }
            }
            if (pairs.isNotEmpty()) yield(DiffnOrientationPlan(problem, unique.keys.toList(), pairs.toList()))
        })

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
