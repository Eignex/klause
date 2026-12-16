package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.evidence.LinearToleranceQualification
import com.eignex.klause.solver.evidence.ToleranceLinearRow
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceProblem.toleranceQualification(stop: ExecutionControl): LinearToleranceQualification? {
    fun interrupted(): Boolean {
        stop.charge(1L)
        return stop()
    }
    if (extensions.isNotEmpty() || interrupted()) return null
    val tolerance = semantics.effective.feasibilityTolerance ?: SourceTolerance()
    val absolute = tolerance.absolute.fraction()
    val scale = if (tolerance.isExact) null else toleranceRowScale(stop) ?: return null
    return LinearToleranceQualification(
        integers = variableValues.map {
            if (interrupted()) return null
            it.integer
        },
        variableBounds = variableValues.map {
            if (interrupted()) return null
            it.lower?.fraction() to it.upper?.fraction()
        },
        rows = rowValues.mapIndexed { index, row ->
            if (interrupted()) return null
            val columns = IntArray(row.termValues.size)
            val coefficients = Array(columns.size) { position ->
                if (interrupted()) return null
                val term = row.termValues[position]
                columns[position] = term.column
                term.coefficient.fraction()
            }
            ToleranceLinearRow(
                columns,
                coefficients,
                row.lower?.fraction(),
                row.upper?.fraction(),
                row.indicator?.let {
                    mapOf(it.column to if (it.whenOne) BigFraction.ONE else BigFraction.ZERO)
                }.orEmpty(),
                scale?.absoluteSlack(absolute, scale.exponent(index)) ?: absolute,
            )
        },
        objective = objective?.termValues.orEmpty().map { term ->
            if (interrupted()) return null
            term.column to term.coefficient.fraction()
        },
        objectiveConstant = objective?.constant?.fraction() ?: BigFraction.ZERO,
        minimize = objective?.sense != ObjectiveSense.MAXIMIZE,
        tolerance = tolerance,
        cancellation = stop,
    )
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
