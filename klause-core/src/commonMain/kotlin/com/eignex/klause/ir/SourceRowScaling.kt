package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ToleranceRowScale
import com.eignex.util.numbers.toDouble

// One group per source row, over declaration-order columns; null once `control` stops.
internal fun LinearSourceProblem.equilibratedRowScale(control: ExecutionControl): ToleranceRowScale? =
    ToleranceRowScale.of(variableValues.size, rowValues.size, { 1 }, control) { group, _, entry ->
        val row = rowValues[group]
        val cols = row.doubleColumns
        val coeffs = row.doubleCoeffs
        if (cols != null && coeffs != null) {
            for (i in cols.indices) entry(cols[i], coeffs[i])
        } else {
            for (term in row.termValues) entry(term.column, term.coefficient.toDouble())
        }
    }

@InternalKlauseApi
interface GuardedLinearRows {
    val guardedToleranceRows: List<LinearRow>
}

// An inactive guard consumes no allowance but maintains the same side indexes as an active one.
@InternalKlauseApi
val Factor.toleranceRows: List<LinearRow>
    get() = when (this) {
        is GuardedLinearRows -> guardedToleranceRows
        else -> when (val form = linearForm) {
            is LinearForm.Conjunction -> form.rowsForTolerance()
            else -> form?.rows.orEmpty()
        }
    }

// One group per factor holding its `toleranceRows`, over Boolean, then integer, then real columns; null once
// `control` stops.
internal fun Problem.equilibratedRowScale(control: ExecutionControl): ToleranceRowScale? {
    val rows = Array<List<LinearRow>>(factors.size) { emptyList() }
    for (index in factors.indices) {
        if (control.stoppedAfter()) return null
        rows[index] = factors[index].toleranceRows
    }
    val columns = numBoolVars + numIntVars + numRealVars
    return ToleranceRowScale.of(columns, factors.size, { rows[it].size }, control) { group, position, entry ->
        val row = rows[group][position]
        val constants = row.constants
        for (index in 0 until row.size) {
            val reference = row.ref(index)
            val column = when {
                Term.isBool(reference) -> Lit.variable(Term.lit(reference))
                Term.isInt(reference) -> numBoolVars + Term.intVar(reference)
                else -> numBoolVars + numIntVars + Term.realVar(reference)
            }
            when (constants) {
                is IntegralConstants -> entry(column, constants.exactCoeff(index).toDouble())
                is RealConstants -> constants.forEachSource(index) { entry(column, it) }
            }
        }
    }
}
