package com.eignex.klause.lp.relaxation

import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.util.ExecutionControl

internal data class NumericalEnvelopeInterval(
    val lower: Double = Double.NEGATIVE_INFINITY,
    val upper: Double = Double.POSITIVE_INFINITY,
) {
    val bounded: Boolean get() = lower.isFinite() && upper.isFinite()
    val fixed: Boolean get() = lower == upper && lower.isFinite()

    fun intersect(other: NumericalEnvelopeInterval): NumericalEnvelopeInterval =
        NumericalEnvelopeInterval(maxOf(lower, other.lower), minOf(upper, other.upper))
}

internal class NumericalEnvelopeRow(
    val columns: IntArray,
    val coefficients: DoubleArray,
    val relation: Relation,
    val rhs: Double,
    val strict: Boolean = false,
)

internal sealed interface NumericalEnvelopeResult {
    class Optimum(val point: DoubleArray, val value: Double) : NumericalEnvelopeResult
    class Recession(val point: DoubleArray, val direction: DoubleArray) : NumericalEnvelopeResult
    data object Infeasible : NumericalEnvelopeResult
    data object Unbounded : NumericalEnvelopeResult
    data object Unavailable : NumericalEnvelopeResult
}

// Every LP column has a real lower side. Free source columns enter as a difference of two genuinely open columns.
internal class NumericalEnvelopeLp(
    private val bounds: List<NumericalEnvelopeInterval>,
    private val rows: List<NumericalEnvelopeRow>,
    private val cancellation: ExecutionControl,
    private val observer: LpCertificationObserver?,
    private val remainingWork: () -> Long?,
) {
    fun solve(costs: DoubleArray, captureRecession: Boolean = false): NumericalEnvelopeResult {
        val builder = LpBuilder()
        val positive = IntArray(bounds.size)
        val negative = IntArray(bounds.size) { -1 }
        for ((column, box) in bounds.withIndex()) {
            cancellation.charge(1)
            if (cancellation() || box.lower > box.upper) return NumericalEnvelopeResult.Unavailable
            val cost = costs.getOrElse(column) { 0.0 }
            if (box.lower.isFinite()) {
                positive[column] = addColumn(builder, box.lower, box.upper, cost)
            } else {
                positive[column] = addColumn(builder, 0.0, maxOf(box.upper, 0.0), cost)
                negative[column] = builder.addOpenAboveRealVar(0.0, -cost)
                if (box.upper < 0.0) {
                    builder.addRealRow(
                        intArrayOf(positive[column], negative[column]), doubleArrayOf(1.0, -1.0),
                        Relation.LE, box.upper,
                    )
                }
            }
        }
        for (row in rows) {
            cancellation.charge(row.columns.size.toLong() + 1)
            if (cancellation()) return NumericalEnvelopeResult.Unavailable
            val size = row.columns.size + row.columns.count { negative[it] >= 0 }
            val columns = IntArray(size)
            val coefficients = DoubleArray(size)
            var slot = 0
            for ((position, column) in row.columns.withIndex()) {
                columns[slot] = positive[column]
                coefficients[slot++] = row.coefficients[position]
                if (negative[column] >= 0) {
                    columns[slot] = negative[column]
                    coefficients[slot++] = -row.coefficients[position]
                }
            }
            builder.addRealRow(columns, coefficients, row.relation, row.rhs)
        }
        cancellation.charge(builder.constructionSize)
        if (cancellation()) return NumericalEnvelopeResult.Unavailable
        val model = builder.build(Sense.MINIMIZE)
        val remaining = listOfNotNull(cancellation.admission?.quotaAvailable, remainingWork()).minOrNull()
        if (cancellation() || remaining == 0L) return NumericalEnvelopeResult.Unavailable
        val limit = remaining ?: 0L
        return ProductionLpEngineFactory.newGeneralSolver(model, cancellation, limit, LpPricingOptions()).use { owner ->
            val solved = try {
                owner.solve()
            } finally {
                val metrics = owner.lastMetrics
                cancellation.charge(metrics.preparationOps)
                observer?.observeSolve(metrics, component = false)
            }
            when {
                cancellation() -> NumericalEnvelopeResult.Unavailable
                owner.lastTermination == LpFloatTermination.INFEASIBLE_CANDIDATE -> NumericalEnvelopeResult.Infeasible
                owner.lastTermination == LpFloatTermination.UNBOUNDED_CANDIDATE -> {
                    val ray = if (captureRecession) owner.floatRecession else null
                    if (ray == null) NumericalEnvelopeResult.Unbounded else {
                        cancellation.charge(2L * bounds.size)
                        val point = project(ray.point.primal, positive, negative)
                        val direction = project(ray.direction, positive, negative)
                        if (point == null || direction == null || cancellation()) NumericalEnvelopeResult.Unavailable
                        else NumericalEnvelopeResult.Recession(point, direction)
                    }
                }
                solved?.optimal != true || !solved.objective.isFinite() -> NumericalEnvelopeResult.Unavailable
                else -> {
                    val point = project(solved.primal, positive, negative)
                    if (point == null) NumericalEnvelopeResult.Unavailable
                    else NumericalEnvelopeResult.Optimum(point, solved.objective)
                }
            }
        }
    }

    private fun project(values: DoubleArray, positive: IntArray, negative: IntArray): DoubleArray? =
        DoubleArray(positive.size) { column ->
            val minus = negative[column]
            values[positive[column]] - if (minus < 0) 0.0 else values[minus]
        }.takeIf { point -> point.all { it.isFinite() } }

    private fun addColumn(builder: LpBuilder, lower: Double, upper: Double, cost: Double): Int =
        if (upper.isFinite()) builder.addRealVar(lower, upper, cost)
        else builder.addOpenAboveRealVar(lower, cost)
}
