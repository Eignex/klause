package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactNonlinearTable
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.authoredSize
import com.eignex.klause.ir.linear.ExactWitness
import com.eignex.klause.ir.linear.exactComparison
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.powerBySquaring
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal fun verifyRealCoordinates(
    model: Problem,
    sample: Sample,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Verification<Sample, Unit> {
    if (cancellation.stoppedAfter()) return Verification.Indeterminate("source coordinate check cancelled")
    if (model.factors.any { it is AllDifferent } &&
        (sample.numIntVars != model.numIntVars || sample.numBoolVars != model.numBoolVars)
    ) return Verification.Rejected("assignment does not cover distinctness coordinates")
    for ((id, factor) in model.factors.withIndex()) {
        if (cancellation.stoppedAfter()) return Verification.Indeterminate("source coordinate check cancelled")
        if (!(factor is Abs && !factor.isReal) &&
            !(factor is AllDifferent && factor.variables.reals.isEmpty())
        ) continue
        if (sample.numIntVars != model.numIntVars) {
            return Verification.Rejected("assignment does not cover the integer variables")
        }
        val valid = when (factor) {
            is Abs -> factor.isSatisfied(sample::exactIntValue)
            is AllDifferent -> if (factor.isAffine) {
                factor.isSatisfied(sample::exactIntValue, sample::boolValue) {
                    error("integer distinct operand has a real coordinate")
                }
            } else factor.isSatisfied(sample)
            else -> false
        }
        if (cancellation()) return Verification.Indeterminate("real witness check cancelled")
        if (!valid) {
            return Verification.Rejected("integer factor $id refutes the assignment")
        }
    }
    val discreteRows = DiscreteFloatRows(model)
    if (!discreteRows.isEmpty) {
        if (sample.numIntVars != model.numIntVars || sample.numBoolVars != model.numBoolVars) {
            return Verification.Rejected("assignment does not cover the discrete variables")
        }
        val violated = discreteRows.violatedBy(sample, cancellation)
            ?: return Verification.Indeterminate("discrete row check undecided or cancelled")
        if (violated.isNotEmpty()) return Verification.Rejected("factor ${violated[0]} refutes the assignment")
    }
    if (model.numRealVars == 0) return Verification.Accepted(Candidate(sample, Unit))
    val reals = if (model.factors.any { it is RealFiniteDomain }) {
        when (val membership = checkRealFiniteDomains(model, sample, cancellation)) {
            is Verification.Accepted -> membership.candidate.assignment
            is Verification.Rejected -> return membership
            is Verification.Indeterminate -> return membership
        }
    } else sample.exactReals ?: return Verification.Indeterminate("continuous values are not certified")
    if (reals.size != model.numRealVars) return Verification.Rejected("assignment does not cover the real variables")
    for (id in reals.indices) {
        if (cancellation.stoppedAfter()) return Verification.Indeterminate("source coordinate check cancelled")
        val lower = BigFraction.ofDouble(model.realLower[id])
        val upper = BigFraction.ofDouble(model.realUpper[id])
        if ((lower != null && reals[id] < lower) || (upper != null && reals[id] > upper)) {
            return Verification.Rejected("real $id is outside its declared range")
        }
    }
    val point = ExactRealPoint(sample, reals)
    for ((id, factor) in model.factors.withIndex()) {
        if (cancellation.stoppedAfter()) return Verification.Indeterminate("source coordinate check cancelled")
        if (factor.variables.reals.isEmpty() || factor is RealFiniteDomain) continue
        checkExactRealRelation(id, factor, point, cancellation)?.let { return it }
    }
    return if (cancellation()) Verification.Indeterminate("source coordinate check cancelled")
    else Verification.Accepted(Candidate(sample, Unit))
}

// A sample read at its rational real coordinates `reals`: real column `j` is `reals(j)` and integer `v` is column
// `reals.size + v`.
internal class ExactRealPoint(val sample: Sample, val reals: List<BigFraction>) : ExactWitness {
    override fun truth(boolVar: Int): Boolean = sample.boolValue(boolVar)
    override fun at(column: Int): BigFraction = if (column < reals.size) reals[column] else {
        BigFraction.ofInteger(sample.exactIntValue(column - reals.size))
    }

    fun termValue(ref: Int): BigFraction = if (Term.isInt(ref)) {
        BigFraction.ofInteger(sample.exactIntValue(Term.intVar(ref)))
    } else reals[Term.realVar(ref)]
}

// The exact verdict of one relation over real coordinates other than a finite membership: null when the relation
// holds at `point`.
internal fun checkExactRealRelation(
    id: Int,
    factor: Factor,
    point: ExactRealPoint,
    cancellation: ExecutionControl,
): Verification<Nothing, Nothing>? {
    val sample = point.sample
    val reals = point.reals
    if (factor is AllDifferent) {
        return if (factor.isSatisfied(sample::exactIntValue, sample::boolValue, reals::get)) null
        else Verification.Rejected("real factor $id refutes the assignment")
    }
    if (factor is RealFunction) {
        val arith = TranscendentalArithmetic(cancellation)
        val args = List(factor.arguments.size) { ExactBox.point(reals[factor.arguments[it]]) }
        val img = ExactNonlinearTable.forward(factor.toNonlinearOperator(), args, arith)
        if (cancellation()) return Verification.Indeterminate("source function check cancelled")
        val target = reals[factor.result]
        if (img.isEmpty || target !in img) return Verification.Rejected("real factor $id refutes the assignment")
        return if (img.isPoint && img.lower == target) null
        else Verification.Indeterminate("exact real function verification requires symbolic equality")
    }
    if (factor is Power) {
        val base = factor.base
        if (base is Power.Coordinate.Real) {
            val matches = rationalPowerEquals(reals[base.id.index], factor.exponent,
                reals[(factor.result as Power.Coordinate.Real).id.index], cancellation)
                ?: return Verification.Indeterminate("source power check unavailable or cancelled")
            if (cancellation()) return Verification.Indeterminate("source power check cancelled")
            return if (matches) null else Verification.Rejected("real factor $id refutes the assignment")
        }
    }
    if (factor is Product && !factor.isInteger) {
        if (point.termValue(factor.aRef) * point.termValue(factor.bRef) != reals[factor.result]) {
            return Verification.Rejected("real factor $id refutes the assignment")
        }
        val choices = factor.finiteChoices ?: return null
        var admitted = false
        for (index in 0 until choices.size) {
            if (cancellation.stoppedAfter()) return Verification.Indeterminate("source choice check cancelled")
            val matches = reals[choices.operand] == BigFraction.ofDouble(choices.valueAt(index))
            admitted = admitted || matches
            if (choices.hasGuards) {
                val literal = choices.literalAt(index)
                if (Lit.evaluate(literal, sample.boolValue(Lit.variable(literal))) != matches) {
                    return Verification.Rejected("real factor $id refutes its choice guards")
                }
            }
        }
        return if (admitted) null else Verification.Rejected("real factor $id refutes its operand domain")
    }
    if (factor is Abs && factor.isReal) {
        val operand = reals[factor.operand]
        val magnitude = operand.abs()
        return if (magnitude == reals[factor.result]) null
        else Verification.Rejected("real factor $id refutes the assignment")
    }
    if (factor is ArrayMinMax && factor.isReal) {
        var selected = factor.realConstant?.let { BigFraction.ofDouble(it) } ?: reals[factor.xs[0]]
        for (operand in factor.xs) {
            if (cancellation.stoppedAfter()) return Verification.Indeterminate("source extrema check cancelled")
            val value = reals[operand]
            if (if (factor.max) value > selected else value < selected) selected = value
        }
        return if (selected == reals[factor.result]) null
        else Verification.Rejected("real factor $id refutes the assignment")
    }
    if (factor is Element && factor.isReal) {
        val position = factor.positionAt(sample)
            ?: return Verification.Rejected("real factor $id has an invalid index")
        val selected = if (factor.arrIsVars) reals[factor.realEntries[position]]
        else checkNotNull(BigFraction.ofDouble(factor.realConstants[position]))
        return if (selected == reals[factor.result]) null
        else Verification.Rejected("real factor $id refutes the assignment")
    }
    return checkExactRealRows(id, factor, point, cancellation)
}

internal fun Element.positionAt(sample: Sample): Int? {
    val index = sample.exactIntValue(idx)
    return if (index.fitsLong()) position(index.toLongExact()) else null
}

// Whether sample satisfies a clause, cardinality or parity factor. Null for every other kind.
internal fun Factor.booleanTruth(sample: Sample): Boolean? {
    fun holds(literal: Int) = Lit.evaluate(literal, sample.boolValue(Lit.variable(literal)))
    return when (this) {
        is Clause -> literals.any(::holds)
        is Cardinality -> literals.count(::holds) in min..max
        is Xor -> literals.count(::holds) and 1 == targetParity
        else -> null
    }
}

internal inline fun checkFactorLinearRows(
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

internal fun checkExactRealRows(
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

private fun rationalPowerEquals(
    value: BigFraction,
    exponent: Int,
    expected: BigFraction,
    cancellation: ExecutionControl,
): Boolean? {
    if (cancellation.stoppedAfter()) return null
    val direct = when {
        exponent == 0 || value == BigFraction.ONE -> expected == BigFraction.ONE
        value.isZero -> expected.isZero
        value == BigFraction.MINUS_ONE -> expected ==
            if (exponent and 1 == 0) BigFraction.ONE else BigFraction.MINUS_ONE
        expected.isZero || (expected.signum() < 0) != (value.signum() < 0 && exponent and 1 != 0) -> false
        else -> null
    }
    if (direct != null) return direct.takeUnless { cancellation() }
    val numerator = positivePowerEquals(value.num.abs(), exponent, expected.num.abs(), cancellation)
        ?: return null
    if (!numerator) return false.takeUnless { cancellation() }
    val denominator = positivePowerEquals(value.den, exponent, expected.den, cancellation)
    return denominator?.takeUnless { cancellation() }
}

private fun positivePowerEquals(
    value: BigInt,
    exponent: Int,
    expected: BigInt,
    cancellation: ExecutionControl,
): Boolean? {
    if (value == BIG_ONE) return (expected == BIG_ONE).takeUnless { cancellation() }
    val width = expected.magnitudeBitLength().toLong()
    if ((value.magnitudeBitLength() - 1L) * exponent + 1L > width) return false
    val result = powerBySquaring(value, BIG_ONE, exponent,
        step = { if (cancellation.stoppedAfter()) return null }) { left, right ->
        val bits = left.magnitudeBitLength().toLong() + right.magnitudeBitLength()
        if (bits - 1L > width) return false
        if (bits > Int.MAX_VALUE) return null
        (left * right).also { if (cancellation()) return null }
    }
    return if (cancellation()) null else result == expected
}

private fun AllDifferent.isSatisfied(sample: Sample): Boolean {
    val seen = HashSet<BigInt>()
    for (position in vars.indices) {
        if (presents.isNotEmpty()) {
            val literal = presents[position]
            if (!Lit.evaluate(literal, sample.boolValue(Lit.variable(literal)))) continue
        }
        val value = sample.exactIntValue(vars[position])
        if (value.fitsLong() && value.toLongExact() in exceptSet) continue
        if (!seen.add(value)) return false
    }
    return true
}
