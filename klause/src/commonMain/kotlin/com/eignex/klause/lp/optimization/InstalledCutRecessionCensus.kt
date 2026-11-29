package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.sourceLpPoint
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutRecessionCensus(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(80_000_000L, 96L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 3, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }

    fun inspect() {
        funding.grant(Long.MAX_VALUE)
        val started = Monotonic.markNow()
        try {
            inspectFunded()
        } finally {
            observe("Work", funding.spent)
            observe("ModeledAllocation", funding.allocated)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("Stopped", 1L)
        }
    }

    private fun inspectFunded() {
        val context = query.context
        if (context.coordinates != query.coordinates.toSet() ||
            context.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) {
            observe("Unsupported", 1L)
            return
        }
        val selected = template.cuts?.rows.orEmpty().mapIndexedNotNull { id, cut ->
            if (id in query.installedCuts && id in query.checkedCuts &&
                (cut.family == CutFamily.SOURCE_AGGREGATION || cut.family == CutFamily.AGGREGATION_MIR)) id to cut
            else null
        }
        observe("Installed", selected.size.toLong())
        if (selected.isEmpty()) return

        val originals = query.cited.indices.filter {
            it < template.numeric.premiseCount && it !in query.inactive &&
                query.cited[it].second is SourceDerivation.Premise
        }.map { query.rows[it] }
        if (originals.size != context.premiseCount) {
            observe("IncompleteParent", 1L)
            return
        }
        val reals = query.coordinates.indices.filter { query.coordinates[it].kind == SourceCoordinate.Kind.Real }
        if (reals.isEmpty()) {
            observe("NoContinuousDirection", 1L)
            return
        }
        val cutRows = selected.map { it.second.inequality.row(template.indices) }
        observe("SelectedMixed", selected.count { it.second.mixed }.toLong())
        val direction = unitDirection(originals, cutRows, reals) ?: homogeneousDirection(originals, cutRows, reals)
        if (direction == null) {
            observe("DirectionUnavailable", 1L)
            return
        }
        val slopes = ArrayList<BigFraction>(cutRows.size)
        for (row in originals) {
            val derivative = evaluateDerivative(row, direction) ?: return
            if (derivative > BigFraction.ZERO) {
                observe("DirectionDeclined", 1L)
                return
            }
        }
        for (row in cutRows) {
            val derivative = evaluateDerivative(row, direction) ?: return
            if (derivative >= BigFraction.ZERO) {
                observe("DirectionDeclined", 1L)
                return
            }
            slopes += derivative
        }
        if (stop() || query.coordinates.indices.any {
                query.coordinates[it].kind != SourceCoordinate.Kind.Real && !direction[it].isZero
            }) return
        observe("CheckedCommonRecession", 1L)
        observe("DirectionNonzeros", direction.count { !it.isZero }.toLong())
        val derivatives = selected.indices.joinToString(",") { "${selected[it].first}:${slopes[it]}" }
        val values = reals.filter { !direction[it].isZero }.joinToString(",") {
            "${query.coordinates[it].id}:${direction[it]}"
        }
        println("FINITE_CUT_RECESSION derivatives=$derivatives direction=$values")
    }

    private fun unitDirection(
        originals: List<ExactRationalInequality>,
        cuts: List<ExactRationalInequality>,
        reals: List<Int>,
    ): List<BigFraction>? {
        val forbidPositive = BooleanArray(query.coordinates.size)
        val forbidNegative = BooleanArray(query.coordinates.size)
        budget.observe(preparation = query.coordinates.size.toLong())
        funding.charge(0L, 64L + 2L * query.coordinates.size)
        for (row in originals) {
            budget.observe(preparation = 1L + row.columns.size)
            if (stop()) return null
            for ((index, column) in row.columns.withIndex()) {
                val sign = row.coefficients[index].signum()
                if (sign > 0) forbidPositive[column] = true
                if (sign < 0) forbidNegative[column] = true
            }
        }
        for (column in reals) {
            budget.observe(preparation = 2L + cuts.size)
            if (stop()) return null
            val signs = cuts.map { row ->
                row.columns.binarySearch(column).takeIf { it >= 0 }?.let { row.coefficients[it].signum() } ?: 0
            }
            val direction = when {
                !forbidPositive[column] && signs.all { it < 0 } -> BigFraction.ONE
                !forbidNegative[column] && signs.all { it > 0 } -> BigFraction.MINUS_ONE
                else -> continue
            }
            observe("UnitDirection", 1L)
            funding.charge(0L, 64L + query.coordinates.size * 8L)
            return List(query.coordinates.size) { if (it == column) direction else BigFraction.ZERO }
        }
        return null
    }

    private fun homogeneousDirection(
        originals: List<ExactRationalInequality>,
        cuts: List<ExactRationalInequality>,
        reals: List<Int>,
    ): List<BigFraction>? {
        if (stop()) return null
        observe("HomogeneousQueries", 1L)
        val index = IntArray(query.coordinates.size) { -1 }
        for ((target, source) in reals.withIndex()) index[source] = target
        val candidateRows = ArrayList<ExactRationalInequality>()
        for ((rowId, row) in (originals + cuts).withIndex()) {
            val work = 1L + row.columns.size
            budget.observe(preparation = work)
            funding.charge(0L, 64L + 32L * work)
            if (stop()) return null
            val columns = ArrayList<Int>()
            val coefficients = ArrayList<BigFraction>()
            for ((offset, column) in row.columns.withIndex()) {
                if (index[column] < 0) continue
                columns += index[column]
                coefficients += row.coefficients[offset]
            }
            val isInstalled = rowId >= originals.size
            if (columns.isEmpty()) {
                if (isInstalled) return null
                continue
            }
            val side = if (isInstalled) BigFraction.MINUS_ONE else BigFraction.ZERO
            candidateRows += ExactRationalInequality(columns.toIntArray(), coefficients, side)
        }
        val direction = sourceLpPoint(candidateRows, reals.size, budget, stop) ?: return null
        return List(index.size) { if (index[it] >= 0) direction[index[it]] else BigFraction.ZERO }
    }

    private fun evaluateDerivative(row: ExactRationalInequality, direction: List<BigFraction>): BigFraction? {
        budget.observe(refinement = 1L + row.columns.size)
        var value = BigFraction.ZERO
        for ((offset, column) in row.columns.withIndex()) {
            if (stop()) return null
            if (!direction[column].isZero) value += row.coefficients[offset] * direction[column]
        }
        return value
    }
}
