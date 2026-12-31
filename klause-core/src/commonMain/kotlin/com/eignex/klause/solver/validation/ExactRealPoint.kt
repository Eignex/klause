package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.authoredSize
import com.eignex.klause.ir.linear.ExactWitness
import com.eignex.klause.ir.linear.exactComparison
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

// A sample read at its rational real coordinates `reals`: real column `j` is `reals(j)` and integer `v` is column
// `reals.size + v`.
@InternalKlauseApi
class ExactRealPoint(val sample: Sample, val reals: List<BigFraction>) : ExactWitness {
    override fun truth(boolVar: Int): Boolean = sample.boolValue(boolVar)
    override fun at(column: Int): BigFraction = if (column < reals.size) reals[column] else {
        BigFraction.ofInteger(sample.exactIntValue(column - reals.size))
    }

    fun termValue(ref: Int): BigFraction = if (Term.isInt(ref)) {
        BigFraction.ofInteger(sample.exactIntValue(Term.intVar(ref)))
    } else reals[Term.realVar(ref)]
}

@InternalKlauseApi
fun Element.positionAt(sample: Sample): Int? {
    val index = sample.exactIntValue(idx)
    return if (index.fitsLong()) position(index.toLongExact()) else null
}

@InternalKlauseApi
inline fun checkFactorLinearRows(
    factor: Factor,
    truth: (Int) -> Boolean,
    impliedRows: (Linear) -> List<LinearRow>,
    conjunctionRows: (Factor, LinearForm.Conjunction) -> List<LinearRow> = { _, form -> form.rows },
    holds: (index: Int, row: LinearRow) -> Boolean,
): Boolean? = if (factor is Linear && factor.isImplied) {
    val lit = factor.activatorLit
    !Lit.evaluate(lit, truth(Lit.variable(lit))) ||
        impliedRows(factor).withIndex().all { (index, row) -> holds(index, row) }
} else when (val form = factor.linearForm) {
    is LinearForm.Conjunction ->
        conjunctionRows(factor, form).withIndex().all { (index, row) -> holds(index, row) }
    is LinearForm.Disjunction -> form.rows.withIndex().any { (index, row) -> holds(index, row) }
    is LinearForm.Relaxation, null -> null
}

@InternalKlauseApi
fun checkExactRealRows(
    id: Int,
    factor: Factor,
    point: ExactRealPoint,
    cancellation: ExecutionControl,
): Verification<Nothing, Nothing>? {
    val valid = checkFactorLinearRows(
        factor, point::truth,
        impliedRows = { checkNotNull(it.guardedForm).rows },
    ) { _, row -> point.holdsExactly(row, cancellation) }
        ?: return Verification.Indeterminate("real factor $id has no complete witness checker")
    if (cancellation()) return Verification.Indeterminate("source row check cancelled")
    return if (valid) null else Verification.Rejected("real factor $id refutes the assignment")
}

private fun ExactRealPoint.holdsExactly(row: LinearRow, cancellation: ExecutionControl): Boolean {
    if (cancellation.stoppedAfter(row.authoredSize.toLong() + 1L)) return false
    return row.exactComparison(reals.size, row.activator == LinearRow.ALWAYS || truth(row.activator), ::truth)
        .holdsAt(this)
}
