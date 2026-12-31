package com.eignex.klause.solver.validation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.authoredSize
import com.eignex.klause.ir.complemented
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.MeasuredReal
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.powerBySquaring
import com.eignex.util.numbers.toLongExact

// The relations of `RealToleranceScope` at one point, with every residual measured in binary64. A relation of an exact
// component reads a zero slack. A null truth is a residual the measurement leaves undecided, or a cancelled check.
@Suppress("TooManyFunctions")
internal class MeasuredToleranceWitness(
    private val point: Sample,
    private val reals: List<MeasuredReal>,
    policy: SourceTolerance,
    private val cancellation: ExecutionControl,
    private val rowScale: ToleranceRowScale?,
) {
    private val tolerance = MeasuredTolerance(policy)
    private val strictMargin = policy.strictMargin()

    // Whether the current relation read a comparison its measurement leaves open. Such a comparison reads as false, and
    // a relation that fails with one is undecided rather than refuted.
    private var unresolved = false

    private fun refuted(message: String): Verification<Nothing, Nothing> =
        if (unresolved) Verification.Indeterminate("undecided residual: $message") else Verification.Rejected(message)

    fun declaration(id: Int, lowerBound: Double, upperBound: Double, exact: Boolean): Verification<Nothing, Nothing>? {
        unresolved = false
        val lower = MeasuredReal.exact(lowerBound)
        val upper = MeasuredReal.exact(upperBound)
        val holds = (!lower.isDecided || covers(lower - reals[id], tolerance.slack(lower, exact = exact))) &&
            (!upper.isDecided || covers(reals[id] - upper, tolerance.slack(upper, exact = exact)))
        return if (holds) null else refuted("real $id is outside its declared range")
    }

    fun membership(id: Int, factor: RealFiniteDomain, exact: Boolean): Verification<Nothing, Nothing>? {
        unresolved = false
        for (index in 0 until factor.size) {
            if (cancellation.stoppedAfter()) return Verification.Indeterminate("tolerance membership check cancelled")
            if (equals(reals[factor.variable], MeasuredReal.exact(factor.valueAt(index)), exact)) return null
        }
        return refuted("real factor $id refutes its finite membership")
    }

    fun relation(id: Int, factor: Factor, exact: Boolean): Verification<Nothing, Nothing>? {
        unresolved = false
        val holds = when {
            factor is AllDifferent -> distinct(factor)
            factor is Abs && factor.isReal ->
                residual(reals[factor.result], reals[factor.operand].magnitude(), exact)
            factor is ArrayMinMax && factor.isReal ->
                extremum(factor)?.let { residual(reals[factor.result], it, exact) }
            factor is Element && factor.isReal -> {
                val position = factor.positionAt(point)
                    ?: return Verification.Rejected("real factor $id has an invalid index")
                if (factor.arrIsVars) residual(reals[factor.result], reals[factor.realEntries[position]], exact)
                else equals(reals[factor.result], MeasuredReal.exact(factor.realConstants[position]), exact,
                    reals[factor.result].magnitude())
            }
            factor is Product && !factor.isInteger -> product(factor, exact)
            factor is Power && factor.base is Power.Coordinate.Real -> power(factor, exact)
            factor is RealFunction -> realFunction(factor, exact)
            else -> return rows(id, factor, exact, applyStrictMargin = !strictMargin.isZero)
        }
        if (cancellation()) return Verification.Indeterminate("tolerance relation check cancelled")
        return when (holds) {
            true -> null
            false -> refuted("real factor $id refutes the assignment within tolerance")
            null -> Verification.Indeterminate("real factor $id has an undecided residual")
        }
    }

    // An unconditional strict row read as its equilibrated closed margin row with slack capped below the margin.
    fun margin(id: Int, row: Linear, margin: BigFraction): Verification<Nothing, Nothing>? {
        unresolved = false
        val linearRow = checkNotNull(row.linearForm).rows.single()
        val holds = strictMarginHolds(measure(linearRow), linearRow.relation, exponent(id, 0), margin)
        if (cancellation()) return Verification.Indeterminate("tolerance margin check cancelled")
        return if (holds) null else refuted("real factor $id refutes its strict margin")
    }

    fun rows(
        id: Int,
        factor: Factor,
        exact: Boolean,
        applyStrictMargin: Boolean = !strictMargin.isZero && factor.variables.reals.isNotEmpty(),
    ): Verification<Nothing, Nothing>? {
        unresolved = false
        val valid = checkFactorLinearRows(
            factor, point::boolValue,
            impliedRows = { it.toleranceRows() },
            conjunctionRows = { current, form -> if (current is Linear) form.rowsForTolerance() else form.rows },
        ) { index, row -> holds(row, exponent(id, index), exact, applyStrictMargin) }
            ?: return Verification.Indeterminate("real factor $id has no complete witness checker")
        if (cancellation()) return Verification.Indeterminate("tolerance row check cancelled")
        return if (valid) null else refuted("real factor $id refutes the assignment within tolerance")
    }

    private fun exponent(factor: Int, position: Int): Int = rowScale?.exponent(factor, position) ?: 0

    private fun truth(literal: Int): Boolean = Lit.evaluate(literal, point.boolValue(Lit.variable(literal)))

    private fun holds(row: LinearRow, exponent: Int, exact: Boolean, applyStrictMargin: Boolean): Boolean {
        if (cancellation.stoppedAfter(row.authoredSize.toLong() + 1L)) return false
        val active = row.activator == LinearRow.ALWAYS || point.boolValue(row.activator)
        val op = if (active) row.relation else row.relation.complemented()
        val strict = (row.strict == active) && (op == LinearOp.LE || op == LinearOp.GE)
        val measured = measure(row)
        return when {
            applyStrictMargin && (strict || op == LinearOp.NE) && hasRealTerm(row) ->
                strictMarginHolds(measured, op, exponent)
            !strict && op != LinearOp.NE -> {
                val difference = (measured.activity - measured.bound).settled(measured.scale)
                val allowed = tolerance.slack(measured.bound, measured.magnitude, exponent, exact)
                when (op) {
                    LinearOp.LE -> covers(difference, allowed)
                    LinearOp.GE -> covers(-difference, allowed)
                    LinearOp.EQ -> covers(difference.magnitude(), allowed)
                    LinearOp.NE -> error("a disequality reads no slack")
                }
            }
            else -> {
                val difference = (measured.activity - measured.bound).settled(measured.scale)
                val sign = difference.sign() ?: return undecided()
                when (op) {
                    LinearOp.LE -> sign < 0 || (sign == 0 && !strict)
                    LinearOp.GE -> sign > 0 || (sign == 0 && !strict)
                    LinearOp.EQ -> sign == 0
                    LinearOp.NE -> sign != 0
                }
            }
        }
    }

    private fun hasRealTerm(row: LinearRow): Boolean {
        for (index in 0 until row.size) {
            if (Term.isReal(row.ref(index))) return true
        }
        return false
    }

    private fun strictMarginHolds(
        measured: MeasuredRow,
        op: LinearOp,
        exponent: Int,
        margin: BigFraction = strictMargin,
    ): Boolean {
        val rowMargin = MeasuredReal.of(margin).scaled(-exponent)
        fun sideHolds(side: LinearOp): Boolean {
            val bound = if (side == LinearOp.LE) measured.bound - rowMargin else measured.bound + rowMargin
            val rowSlack = tolerance.slack(bound, measured.magnitude, exponent)
            val marginCap = rowMargin * STRICT_MARGIN_SLACK_SHARE
            val allowed = if (!rowSlack.isDecided || !marginCap.isDecided) MeasuredReal.UNDECIDED
            else minOf(rowSlack, marginCap)
            val miss = if (side == LinearOp.LE) measured.activity - bound else bound - measured.activity
            return covers(miss, allowed)
        }
        return when (op) {
            LinearOp.LE, LinearOp.GE -> sideHolds(op)
            LinearOp.NE -> {
                val saved = unresolved
                if (sideHolds(LinearOp.LE) || sideHolds(LinearOp.GE)) {
                    unresolved = saved
                    true
                } else {
                    false
                }
            }
            LinearOp.EQ -> error("equality is not strict")
        }
    }

    private class MeasuredRow(
        val activity: MeasuredReal,
        val magnitude: MeasuredReal,
        val bound: MeasuredReal,
        val scale: Double,
    )

    private fun measure(row: LinearRow): MeasuredRow {
        val constants = row.constants
        val activity = MeasuredReal.Sum()
        val magnitude = MeasuredReal.Sum()
        fun add(coefficient: MeasuredReal, value: MeasuredReal) {
            cancellation.charge(1L)
            activity.addProduct(coefficient, value)
            if (tolerance.readsRelative) magnitude.addProductMagnitude(coefficient, value)
        }
        for (index in 0 until row.size) {
            val value = termValue(row.ref(index))
            when (constants) {
                is IntegralConstants -> add(measured(constants.exactCoeff(index)), value)
                is RealConstants -> constants.forEachSource(index) { add(MeasuredReal.exact(it), value) }
            }
        }
        val bound = when (constants) {
            is IntegralConstants -> measured(constants.exactBound)
            is RealConstants -> MeasuredReal.exact(constants.bound)
        }
        return MeasuredRow(activity.total(), magnitude.total(), bound, activity.scale + bound.magnitude().hi)
    }

    private fun termValue(reference: Int): MeasuredReal = when {
        Term.isBool(reference) -> if (truth(Term.lit(reference))) MeasuredReal.ONE else MeasuredReal.ZERO
        Term.isInt(reference) -> measured(point.exactIntValue(Term.intVar(reference)))
        else -> reals[Term.realVar(reference)]
    }

    private fun distinct(factor: AllDifferent): Boolean? {
        val values = factor.operands.map { operand ->
            if (cancellation.stoppedAfter()) return null
            val references = operand.references
            val sum = MeasuredReal.Sum().add(MeasuredReal.of(operand.constant))
            operand.coefficients.forEachIndexed { index, coefficient ->
                sum.addProduct(MeasuredReal.of(coefficient), termValue(references[index]))
            }
            sum.settled()
        }
        val allDistinct = measuredDistinct(values) ?: return null
        return allDistinct == (factor.activator == LinearRow.ALWAYS || point.boolValue(factor.activator))
    }

    // `result = value` read as the row `result - value = 0`.
    private fun residual(result: MeasuredReal, value: MeasuredReal, exact: Boolean): Boolean =
        covers((result - value).magnitude(), tolerance.residualSlack(result, value, exact))

    // `result = constant` with the slack of a bound.
    private fun equals(
        result: MeasuredReal,
        constant: MeasuredReal,
        exact: Boolean,
        magnitude: MeasuredReal = MeasuredReal.ZERO,
    ): Boolean = covers((result - constant).magnitude(), tolerance.slack(constant, magnitude, exact = exact))

    private fun extremum(factor: ArrayMinMax): MeasuredReal? {
        val values = ArrayList<MeasuredReal>(factor.xs.size + if (factor.realConstant != null) 1 else 0)
        factor.realConstant?.let { values += MeasuredReal.exact(it) }
        for (operand in factor.xs) {
            if (cancellation.stoppedAfter()) return null
            values += reals[operand]
        }
        return measuredExtremum(values, factor.max)
    }

    private fun product(factor: Product, exact: Boolean): Boolean? {
        val result = reals[factor.result]
        val choices = factor.finiteChoices
        if (choices == null) {
            val left = termValue(factor.aRef)
            val expected = left * termValue(factor.bRef)
            return if (factor.quotientTolerance) {
                covers((result - expected).magnitude(), tolerance.quotientResidualSlack(result, expected, left, exact))
            } else {
                residual(result, expected, exact)
            }
        }
        val other = reals[if (choices.operand == factor.a) factor.b else factor.a]
        fun selects(choice: Double): Boolean {
            val value = MeasuredReal.exact(choice)
            val expected = value * other
            val holds = if (factor.quotientTolerance) {
                val divisor = if (choices.operand == factor.a) value else other
                val slack = tolerance.quotientResidualSlack(result, expected, divisor, exact)
                covers((result - expected).magnitude(), slack)
            } else {
                residual(result, expected, exact)
            }
            return equals(reals[choices.operand], value, exact) && holds
        }
        var selected: Double? = null
        for (index in 0 until choices.size) {
            if (cancellation.stoppedAfter()) return null
            val choice = choices.valueAt(index)
            if (!choices.hasGuards) {
                if (selects(choice)) return true
            } else if (truth(choices.literalAt(index))) {
                if (selected != null && selected != choice) return false
                selected = choice
            }
        }
        val member = selected ?: return false
        for (index in 0 until choices.size) {
            if (choices.valueAt(index) == member && !truth(choices.literalAt(index))) return false
        }
        return selects(member)
    }

    // A power outside the binary64 range is farther from any finite result than a relative slack below one reaches.
    private fun power(factor: Power, exact: Boolean): Boolean? {
        val base = reals[(factor.base as Power.Coordinate.Real).id.index]
        val result = reals[(factor.result as Power.Coordinate.Real).id.index]
        if (factor.exponent == 0) return equals(result, MeasuredReal.ONE, exact, result.magnitude())
        val value = powerBySquaring(base, MeasuredReal.ONE, factor.exponent,
            step = { if (cancellation.stoppedAfter()) return null }) { left, right -> left * right }
        return if (value.isDecided) residual(result, value, exact) else !exact && tolerance.relativeCoversAll
    }

    private fun realFunction(factor: RealFunction, exact: Boolean): Boolean? {
        val arguments = List(factor.arguments.size) { reals[factor.arguments[it]] }
        val value = measuredFunction(factor.toNonlinearOperator(), arguments) { cancellation.charge(1) }
        if (cancellation()) return null
        return value != null && residual(reals[factor.result], value, exact)
    }

    private fun covers(miss: MeasuredReal, slack: MeasuredReal): Boolean = miss.coveredBy(slack) ?: undecided()

    private fun undecided(): Boolean {
        unresolved = true
        return false
    }
}

private fun measured(value: BigInt): MeasuredReal {
    if (value.fitsLong()) {
        val long = value.toLongExact()
        if (long in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) return MeasuredReal.exact(long.toDouble())
    }
    return MeasuredReal.of(BigFraction.ofInteger(value))
}
