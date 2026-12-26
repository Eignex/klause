package com.eignex.klause.lp

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.linearRows
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// The witness fixes every conditional row, disjunct and disequality side, leaving a polyhedron inside the
// model that contains it; a rational recession direction strictly decreasing the objective is then a ray of
// the model. The cone of a rational polyhedron holding a mixed-integer point is the cone of its
// mixed-integer hull (R. R. Meyer, "On the existence of optimal solutions to integer and mixed-integer
// programming problems", Math. Programming 7, 1974, https://doi.org/10.1007/BF01585518), so the direction
// scales to integral integer steps.
//
// `false`: this witness's branch carries no such direction (a bounded branch of an unbounded model answers
// that too). `null`: not decided.
internal fun Problem.objectiveUnboundedBelow(
    terms: IntArray,
    coefficients: LongArray,
    witness: ExactWitness,
    cancellation: ExecutionControl = ExecutionControl.Never,
    onWork: (SourceLpWorkStats) -> Unit,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): Boolean? {
    val budget = SourceLpBudget(onWork = onWork, lpTuning = lpTuning)
    return budget.run(emptyList(), numRealVars + numIntVars, cancellation) { token ->
        if (token()) return@run null
        if (terms.isEmpty() || descentSidesClosed(terms, coefficients)) return@run false
        val totalVars = numRealVars + numIntVars
        token.charge(totalVars.toLong() + 1L)
        val point = List(totalVars) { column ->
            if (token()) return@run null
            witness.at(column)
        }
        for (column in numRealVars until point.size) {
            if (token()) return@run null
            if (!point[column].isInteger) return@run null
        }
        val rows = branchRowsAt(witness, token) ?: return@run null
        budget.run(rows, point.size, token) checked@{ checkedToken ->
            if (!point.satisfiesSourceRows(rows, checkedToken)) return@checked null
            val activity = HashMap<Int, BigFraction>()
            for (index in terms.indices) {
                if (checkedToken()) return@checked null
                checkedToken.charge(1L)
                activity.add(numRealVars + terms[index], BigFraction.ofLong(coefficients[index]))
            }
            sourceDescendingDirection(
                rows,
                exactRow(activity, BigFraction.ZERO),
                point.size,
                checkedToken,
                budget,
            )
        }
    }
}

// A model with no disjunct, conditional row or disequality states one cone, so a descent can ask
// `objectiveUnboundedBelow` once instead of rebuilding the exact cone system per improvement.
internal fun Problem.statesOneBranch(): Boolean = factors.all { factor ->
    if (movesNoRay(factor)) return@all true
    factor.linearForm is LinearForm.Conjunction && factor.linearRows.all { row ->
        row.activator == LinearRow.ALWAYS && row.relation != LinearOp.NE
    }
}

private fun Problem.descentSidesClosed(terms: IntArray, coefficients: LongArray): Boolean = terms.indices.all { index ->
    val column = terms[index]
    if (coefficients[index] > 0L) intBounds.hasLower(column) else intBounds.hasUpper(column)
}

// Declared bounds enter as rows, so a declared value set needs no reading: its column is closed on both
// sides and no cone direction moves it.
private fun Problem.branchRowsAt(witness: ExactWitness, token: ExecutionControl): List<ExactRationalInequality>? {
    val rows = ArrayList<ExactRationalInequality>()
    for (integer in 0 until numIntVars) {
        if (token()) return null
        token.charge(1L)
        val column = numRealVars + integer
        intBounds.lowerAsBigInteger(integer)?.let { rows += exactColumnLower(column, it.asFraction()) }
        intBounds.upperAsBigInteger(integer)?.let { rows += exactColumnUpper(column, it.asFraction()) }
    }
    for (real in 0 until numRealVars) {
        if (token()) return null
        token.charge(1L)
        realLower[real].takeIf(Double::isFinite)?.let { rows += exactColumnLower(real, it.asFraction()) }
        realUpper[real].takeIf(Double::isFinite)?.let { rows += exactColumnUpper(real, it.asFraction()) }
    }
    for (factor in factors) {
        if (token()) return null
        if (movesNoRay(factor)) continue
        if (factor.linearForm is LinearForm.Relaxation || factor.linearForm == null) return null
        val comparisons = factor.linearRows.map { row ->
            if (token()) return null
            token.charge(row.size.toLong() + 1L)
            val constants = row.constants
            if (constants is RealConstants &&
                (!constants.bound.isFinite() || (0 until row.size).any { constants.exactCoeff(it) == null })
            ) {
                return null
            }
            row.exactComparison(
                numRealVars,
                row.activator == LinearRow.ALWAYS || witness.truth(row.activator),
                witness::truth,
            )
        }
        if (factor.linearForm is LinearForm.Disjunction) {
            val selected = comparisons.firstOrNull { it.holdsAt(witness) } ?: return null
            selected.rowsInto(rows, witness)
        } else {
            for (comparison in comparisons) comparison.rowsInto(rows, witness)
        }
    }
    return rows.takeUnless { token() }
}

// Such a factor's homogeneous row reads `0 ≤ 0`, so leaving it out relaxes nothing; this is the only way a
// factor outside the linear shapes can appear here.
private fun Problem.movesNoRay(factor: Factor): Boolean =
    factor.intVars.all { intBounds.hasLower(it) && intBounds.hasUpper(it) } &&
        factor.variables.reals.all { realLower[it].isFinite() && realUpper[it].isFinite() }
