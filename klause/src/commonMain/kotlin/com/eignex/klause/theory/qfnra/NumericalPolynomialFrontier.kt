package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.transcendental.inverseNear
import com.eignex.klause.arithmetic.transcendental.numericalLogarithmEndpoint
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.NumericalEnvelopeInterval
import com.eignex.klause.lp.relaxation.NumericalEnvelopeLp
import com.eignex.klause.lp.relaxation.NumericalEnvelopeResult
import com.eignex.klause.lp.relaxation.NumericalEnvelopeRow
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

internal enum class NumericalPolynomialCompletion {
    EXHAUSTED,
    WITNESS,
    UNBOUNDED,
    UNDECIDED,
}

// A child owns its envelopes. Splitting a closed interval covers the parent, including the split point.
internal class NumericalPolynomialFrontier(
    private val envelope: NumericalPolynomialEnvelope,
    private val arithmetic: PolynomialArithmetic,
    private val control: ExecutionControl,
    private val observer: LpCertificationObserver?,
    private val enterNode: () -> Boolean,
    private val remainingWork: () -> Long?,
) {
    private class Child(val boxes: List<NumericalEnvelopeInterval>, val lowerBound: Double)

    fun search(
        root: List<NumericalEnvelopeInterval>,
        costs: DoubleArray,
        objectiveConstant: Double,
        accept: (DoubleArray) -> Boolean,
        canClose: (Double) -> Boolean,
        objectiveGap: (Double) -> Double,
        acceptRay: ((NumericalEnvelopeResult.Recession) -> Boolean)?,
    ): NumericalPolynomialCompletion {
        val pending = ArrayDeque<Child>()
        pending.addLast(Child(root, Double.NEGATIVE_INFINITY))
        var undecidedBound = Double.POSITIVE_INFINITY
        while (pending.isNotEmpty()) {
            if (control()) return NumericalPolynomialCompletion.UNDECIDED
            val child = pending.removeLast()
            if (canClose(child.lowerBound)) continue
            if (!enterNode()) return NumericalPolynomialCompletion.UNDECIDED
            val node = envelope.node(child.boxes, arithmetic)
            if (node == null) {
                undecidedBound = minOf(undecidedBound, child.lowerBound)
                continue
            }
            val result = solve(node, costs, captureRecession = acceptRay != null)
            if (result is NumericalEnvelopeResult.Recession && acceptRay?.invoke(result) == true) {
                return NumericalPolynomialCompletion.UNBOUNDED
            }
            if (result == NumericalEnvelopeResult.Infeasible) continue
            var point = result as? NumericalEnvelopeResult.Optimum
            var active = node
            if (point != null) {
                val value = point.value + objectiveConstant
                if (accept(point.point)) return NumericalPolynomialCompletion.WITNESS
                if (canClose(value)) continue
                when (val interior = interiorProposal(node, costs, point.value + objectiveGap(value) * 0.5)) {
                    InteriorProposal.Infeasible -> continue
                    is InteriorProposal.Point -> {
                        if (accept(interior.point)) return NumericalPolynomialCompletion.WITNESS
                        if (canClose(value)) continue
                    }
                    InteriorProposal.None -> Unit
                }
                if (envelope.circulars.isNotEmpty() && child.boxes === root) {
                    if (circularProposal(node, costs, point.point, accept)) return NumericalPolynomialCompletion.WITNESS
                    if (canClose(value)) continue
                }
                if (envelope.angles.isNotEmpty() && child.boxes === root) {
                    if (angleCornerProposal(node, costs, point.point, accept)) {
                        return NumericalPolynomialCompletion.WITNESS
                    }
                    if (canClose(value)) continue
                }
            }
            if (openSplitColumns(active.bounds).isNotEmpty()) {
                when (val tightened = tighten(active)) {
                    Tightening.Infeasible -> continue
                    Tightening.Unavailable -> {
                        undecidedBound = minOf(undecidedBound, point.bound(objectiveConstant))
                        continue
                    }
                    is Tightening.Box -> active = tightened.node
                }
                when (val tightened = solve(active, costs, captureRecession = acceptRay != null)) {
                    NumericalEnvelopeResult.Infeasible -> continue
                    is NumericalEnvelopeResult.Optimum -> {
                        point = tightened
                        if (accept(point.point)) return NumericalPolynomialCompletion.WITNESS
                        val value = point.bound(objectiveConstant)
                        if (canClose(value)) continue
                        if (envelope.angles.isNotEmpty() && child.boxes === root) {
                            if (angleCornerProposal(active, costs, point.point, accept)) {
                                return NumericalPolynomialCompletion.WITNESS
                            }
                            if (canClose(value)) continue
                        }
                    }
                    is NumericalEnvelopeResult.Recession -> {
                        if (acceptRay?.invoke(tightened) == true) return NumericalPolynomialCompletion.UNBOUNDED
                        point = null
                    }
                    else -> point = null
                }
            }
            if (point == null) {
                undecidedBound = minOf(undecidedBound, child.lowerBound)
                continue
            }
            val proposal = point.point
            val tangentRows = envelope.products.mapNotNull { product ->
                if (product.right != product.left) return@mapNotNull null
                val at = proposal[product.left]
                if (at * at <= proposal[product.result]) return@mapNotNull null
                numericalSquareTangent(product, at).takeIf { it.rhs.isFinite() && it.coefficients[0].isFinite() }
            } + envelope.exponentials.mapNotNull { exponential ->
                arithmetic.step()
                exponential.refineExponential(proposal, arithmetic::step)
            }
            if (tangentRows.isNotEmpty()) {
                val refinedNode = NumericalPolynomialNode(active.bounds, active.rows + tangentRows)
                when (val refined = solve(refinedNode, costs, captureRecession = acceptRay != null)) {
                    NumericalEnvelopeResult.Infeasible -> continue
                    is NumericalEnvelopeResult.Optimum -> {
                        point = refined
                        if (accept(refined.point)) return NumericalPolynomialCompletion.WITNESS
                        if (canClose(refined.bound(objectiveConstant))) continue
                    }
                    is NumericalEnvelopeResult.Recession ->
                        if (acceptRay?.invoke(refined) == true) return NumericalPolynomialCompletion.UNBOUNDED
                    else -> Unit
                }
            }
            val bound = maxOf(child.lowerBound, point.bound(objectiveConstant))
            val column = splitColumn(active.bounds, point.point)
            if (column < 0) {
                undecidedBound = minOf(undecidedBound, bound)
                continue
            }
            val interval = active.bounds[column]
            val middle = middle(interval)
            arithmetic.matrixCells(1, (pending.size + 2L) * active.bounds.size)
            val left = active.bounds.toMutableList()
            val right = active.bounds.toMutableList()
            left[column] = interval.copy(upper = middle)
            right[column] = interval.copy(lower = middle)
            if (point.point[column] <= middle) {
                pending.addLast(Child(right, bound))
                pending.addLast(Child(left, bound))
            } else {
                pending.addLast(Child(left, bound))
                pending.addLast(Child(right, bound))
            }
        }
        return if (!control() && (undecidedBound == Double.POSITIVE_INFINITY || canClose(undecidedBound))) {
            NumericalPolynomialCompletion.EXHAUSTED
        } else NumericalPolynomialCompletion.UNDECIDED
    }

    private fun NumericalEnvelopeResult.Optimum?.bound(constant: Double): Double =
        this?.let { it.value + constant }?.takeIf { it.isFinite() } ?: Double.NEGATIVE_INFINITY

    private sealed interface Tightening {
        class Box(val node: NumericalPolynomialNode) : Tightening
        data object Infeasible : Tightening
        data object Unavailable : Tightening
    }

    private fun tighten(root: NumericalPolynomialNode): Tightening {
        var node = root
        while (!control()) {
            val open = openSplitColumns(node.bounds)
            if (open.isEmpty()) return Tightening.Box(node)
            val tightened = node.bounds.toMutableList()
            if (!tightenExponentialInputs(node, tightened)) return Tightening.Infeasible
            if (!tightenOpenProductInputs(node, tightened)) return Tightening.Infeasible
            for (product in envelope.products.asReversed()) {
                arithmetic.step()
                if (product.left != product.right || tightened[product.left].bounded) continue
                val upper = when (val query = endpoint(node, product.result, upper = true)) {
                    NumericalEnvelopeResult.Infeasible -> return Tightening.Infeasible
                    is NumericalEnvelopeResult.Optimum -> (-query.value).nextUp()
                    else -> continue
                }
                val radius = sqrt(maxOf(0.0, upper)).nextUp()
                if (radius.isFinite()) {
                    val implied = NumericalEnvelopeInterval(-radius, radius)
                    tightened[product.left] = tightened[product.left].intersect(implied)
                }
            }
            for (column in open) {
                val current = tightened[column]
                var lo = current.lower
                var hi = current.upper
                if (!lo.isFinite()) when (val query = endpoint(node, column, upper = false)) {
                    NumericalEnvelopeResult.Infeasible -> return Tightening.Infeasible
                    is NumericalEnvelopeResult.Optimum -> lo = query.value.nextDown()
                    else -> Unit
                }
                if (!hi.isFinite()) when (val query = endpoint(node, column, upper = true)) {
                    NumericalEnvelopeResult.Infeasible -> return Tightening.Infeasible
                    is NumericalEnvelopeResult.Optimum -> hi = (-query.value).nextUp()
                    else -> Unit
                }
                tightened[column] = NumericalEnvelopeInterval(lo, hi)
            }
            if (tightened == node.bounds) {
                return if (node !== root && envelope.exponentials.isNotEmpty()) Tightening.Box(node)
                else Tightening.Unavailable
            }
            node = envelope.node(tightened, arithmetic) ?: return Tightening.Unavailable
        }
        return Tightening.Unavailable
    }

    private fun tightenExponentialInputs(
        node: NumericalPolynomialNode,
        tightened: MutableList<NumericalEnvelopeInterval>,
    ): Boolean {
        for (exponential in envelope.exponentials.asReversed()) {
            arithmetic.step()
            val column = exponential.argument
            val current = tightened[column]
            var lower = current.lower
            var upper = current.upper
            if (!lower.isFinite()) when (val query = endpoint(node, exponential.result, upper = false)) {
                NumericalEnvelopeResult.Infeasible -> return false
                is NumericalEnvelopeResult.Optimum -> {
                    val bound = query.value.nextDown()
                    numericalLogarithmEndpoint(bound, upper = false, arithmetic::step)?.let { lower = it }
                }
                else -> Unit
            }
            if (!upper.isFinite()) when (val query = endpoint(node, exponential.result, upper = true)) {
                NumericalEnvelopeResult.Infeasible -> return false
                is NumericalEnvelopeResult.Optimum -> {
                    val bound = (-query.value).nextUp()
                    numericalLogarithmEndpoint(bound, upper = true, arithmetic::step)?.let { upper = it }
                }
                else -> Unit
            }
            tightened[column] = NumericalEnvelopeInterval(lower, upper)
        }
        return true
    }

    private fun tightenOpenProductInputs(
        node: NumericalPolynomialNode,
        tightened: MutableList<NumericalEnvelopeInterval>,
    ): Boolean {
        for (product in envelope.products.asReversed()) {
            arithmetic.step()
            val left = tightened[product.left]
            val right = tightened[product.right]
            val (operand, divisor) = when {
                !left.bounded && right.bounded && (right.lower > 0.0 || right.upper < 0.0) -> product.left to right
                !right.bounded && left.bounded && (left.lower > 0.0 || left.upper < 0.0) -> product.right to left
                else -> continue
            }
            var (lower, upper) = tightened[product.result]
            if (!lower.isFinite()) when (val query = endpoint(node, product.result, upper = false)) {
                NumericalEnvelopeResult.Infeasible -> return false
                is NumericalEnvelopeResult.Optimum -> lower = query.value.nextDown()
                else -> Unit
            }
            if (!upper.isFinite()) when (val query = endpoint(node, product.result, upper = true)) {
                NumericalEnvelopeResult.Infeasible -> return false
                is NumericalEnvelopeResult.Optimum -> upper = (-query.value).nextUp()
                else -> Unit
            }
            tightened[product.result] = NumericalEnvelopeInterval(lower, upper)
            val first = lower / divisor.lower
            val second = lower / divisor.upper
            val third = upper / divisor.lower
            val fourth = upper / divisor.upper
            val implied = NumericalEnvelopeInterval(minOf(first, second, third, fourth).nextDown(),
                maxOf(first, second, third, fourth).nextUp())
            tightened[operand] = tightened[operand].intersect(implied)
        }
        return true
    }

    private fun openSplitColumns(bounds: List<NumericalEnvelopeInterval>): Set<Int> {
        val open = LinkedHashSet<Int>()
        for (product in envelope.products) {
            arithmetic.step()
            if (bounds[product.left].fixed || bounds[product.right].fixed) continue
            for (column in product.variables) if (!bounds[column].bounded) open.add(column)
        }
        for (exponential in envelope.exponentials) {
            arithmetic.step()
            if (!bounds[exponential.argument].bounded) open.add(exponential.argument)
        }
        for (circular in envelope.circulars) {
            arithmetic.step()
            if (!bounds[circular.argument].bounded) open.add(circular.argument)
        }
        for (angle in envelope.angles) {
            arithmetic.step()
            if (!bounds[angle.ordinate].bounded) open.add(angle.ordinate)
            if (!bounds[angle.abscissa].bounded) open.add(angle.abscissa)
        }
        return open
    }

    private fun circularProposal(
        node: NumericalPolynomialNode,
        costs: DoubleArray,
        point: DoubleArray,
        accept: (DoubleArray) -> Boolean,
    ): Boolean {
        for (circular in envelope.circulars) {
            arithmetic.step()
            val column = circular.argument
            val box = node.bounds[column]
            if (box.fixed) continue
            val angle = circular.function.inverseNear(point[circular.result], point[column], box.lower, box.upper)
            if (!angle.isFinite() || angle == point[column]) continue
            arithmetic.matrixCells(1, node.bounds.size.toLong())
            val fixed = node.bounds.toMutableList()
            fixed[column] = NumericalEnvelopeInterval(angle, angle)
            // Only the source checker can use the solution on this slice as evidence.
            val proposal = solve(NumericalPolynomialNode(fixed, node.rows), costs) as? NumericalEnvelopeResult.Optimum
            if (proposal != null && accept(proposal.point)) return true
        }
        return false
    }

    private fun angleCornerProposal(
        node: NumericalPolynomialNode,
        costs: DoubleArray,
        point: DoubleArray,
        accept: (DoubleArray) -> Boolean,
    ): Boolean {
        for (angle in envelope.angles) {
            arithmetic.step()
            if (angle.ordinate == angle.abscissa) continue
            val y = node.bounds[angle.ordinate]
            val x = node.bounds[angle.abscissa]
            if (y.fixed && x.fixed) continue
            val target = point[angle.result]
            val candidates = buildList {
                if (y.lower <= 0.0 && y.upper >= 0.0 && x.lower < 0.0) {
                    // The negative axis can attain the principal maximum even when both sides are open.
                    add(0.0 to (-1.0).coerceIn(x.lower, minOf(x.upper, -Double.MIN_VALUE)))
                }
                if (y.bounded && x.bounded) {
                    // A projected endpoint may extend one float beyond the source tolerance band.
                    val lowY = if (y.fixed) y.lower else y.lower.nextUp()
                    val highY = if (y.fixed) y.upper else y.upper.nextDown()
                    val lowX = if (x.fixed) x.lower else x.lower.nextUp()
                    val highX = if (x.fixed) x.upper else x.upper.nextDown()
                    add(lowY to lowX)
                    add(lowY to highX)
                    add(highY to lowX)
                    add(highY to highX)
                }
            }
            for ((ordinate, abscissa) in candidates.distinct().sortedBy { (a, b) -> abs(atan2(a, b) - target) }) {
                arithmetic.matrixCells(1, node.bounds.size.toLong())
                val fixed = node.bounds.toMutableList()
                fixed[angle.ordinate] = NumericalEnvelopeInterval(ordinate, ordinate)
                fixed[angle.abscissa] = NumericalEnvelopeInterval(abscissa, abscissa)
                // A corner slice can propose a point but cannot close the enclosing box.
                val slice = NumericalPolynomialNode(fixed, node.rows)
                val proposal = solve(slice, costs) as? NumericalEnvelopeResult.Optimum
                if (proposal != null && accept(proposal.point)) return true
            }
        }
        return false
    }

    private fun endpoint(node: NumericalPolynomialNode, column: Int, upper: Boolean): NumericalEnvelopeResult {
        val costs = DoubleArray(envelope.columns)
        costs[column] = if (upper) -1.0 else 1.0
        return solve(node, costs)
    }

    private sealed interface InteriorProposal {
        class Point(val point: DoubleArray) : InteriorProposal
        data object Infeasible : InteriorProposal
        data object None : InteriorProposal
    }

    private fun interiorProposal(
        node: NumericalPolynomialNode,
        objective: DoubleArray,
        cutoff: Double,
    ): InteriorProposal {
        if (node.rows.none { it.strict }) return InteriorProposal.None
        val margin = node.bounds.size
        arithmetic.matrixCells(node.rows.size.toLong(), margin.toLong() + node.rows.size + 2)
        val rows = node.rows.map { row ->
            arithmetic.step()
            if (!row.strict) row else NumericalEnvelopeRow(row.columns + margin,
                row.coefficients + (if (row.relation == Relation.LE) 1.0 else -1.0), row.relation, row.rhs)
        }
        val bounds = node.bounds + NumericalEnvelopeInterval(0.0, 1.0)
        val costs = DoubleArray(margin + 1)
        costs[margin] = -1.0
        val terms = objective.indices.filter { objective[it] != 0.0 }
        // A zero gap asks for a point on the float optimum's face.
        if (terms.isNotEmpty() && cutoff.isFinite()) {
            val cutoffRow = NumericalEnvelopeRow(terms.toIntArray(),
                DoubleArray(terms.size) { objective[terms[it]] }, Relation.LE, cutoff)
            val face = solve(NumericalPolynomialNode(bounds, rows + cutoffRow), costs)
                as? NumericalEnvelopeResult.Optimum
            if (face != null && face.point[margin] > 0.0) return InteriorProposal.Point(face.point)
        }
        return when (val full = solve(NumericalPolynomialNode(bounds, rows), costs)) {
            NumericalEnvelopeResult.Infeasible -> InteriorProposal.Infeasible
            is NumericalEnvelopeResult.Optimum ->
                if (full.point[margin] > 0.0) InteriorProposal.Point(full.point) else InteriorProposal.Infeasible
            else -> InteriorProposal.None
        }
    }

    private fun solve(
        node: NumericalPolynomialNode,
        costs: DoubleArray,
        captureRecession: Boolean = false,
    ): NumericalEnvelopeResult = arithmetic.execution.handoff {
        NumericalEnvelopeLp(node.bounds, node.rows, control, observer, remainingWork).solve(costs, captureRecession)
    }

    private fun splitColumn(bounds: List<NumericalEnvelopeInterval>, point: DoubleArray): Int {
        var selected = -1
        var width = 0.0
        fun consider(column: Int) {
            arithmetic.step()
            val interval = bounds[column]
            if (!interval.bounded) return
            val middle = middle(interval)
            if (middle <= interval.lower || middle >= interval.upper) return
            val span = interval.upper * 0.5 - interval.lower * 0.5
            val scaled = span / maxOf(1.0, abs(middle))
            if (scaled > width) {
                selected = column
                width = scaled
            }
        }
        for (product in envelope.products) {
            arithmetic.step()
            if (point[product.left] * point[product.right] == point[product.result]) continue
            for (column in product.variables) consider(column)
        }
        for (exponential in envelope.exponentials) consider(exponential.argument)
        for (circular in envelope.circulars) consider(circular.argument)
        for (angle in envelope.angles) {
            consider(angle.ordinate)
            consider(angle.abscissa)
            if (bounds[angle.ordinate].lower <= 0.0 && bounds[angle.ordinate].upper >= 0.0) {
                angle.negativeZeroOrdinate?.let(::consider)
                if (bounds[angle.abscissa].lower <= 0.0 && bounds[angle.abscissa].upper >= 0.0) {
                    angle.negativeZeroAbscissa?.let(::consider)
                }
            }
        }
        return selected
    }

    private fun middle(interval: NumericalEnvelopeInterval): Double = interval.lower * 0.5 + interval.upper * 0.5
}
