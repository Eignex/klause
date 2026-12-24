package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.validation.EXACT_WITNESS_POWER_BITS
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.solver.validation.checkNonlinearSourceWitness
import com.eignex.klause.solver.validation.checkNumericalSourceWitness
import com.eignex.klause.solver.validation.predicateValue
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt

internal fun PreparedLinearSource.check(sample: Sample, stop: ExecutionControl): LinearSourceCheck =
    checkColumns(stop) { reference ->
        when {
            Term.isBool(reference) -> {
                val lit = Term.lit(reference)
                val id = Lit.variable(lit)
                if (id >= sample.numBoolVars) return LinearSourceCheck.Rejected
                if (Lit.evaluate(lit, sample.boolValue(id))) BigFraction.ONE else BigFraction.ZERO
            }
            Term.isInt(reference) -> {
                val id = Term.intVar(reference)
                if (id >= sample.numIntVars) return LinearSourceCheck.Rejected
                BigFraction.of(sample.exactIntValue(id), BIG_ONE)
            }
            else -> {
                val id = Term.realVar(reference)
                if (id >= sample.numRealVars) return LinearSourceCheck.Rejected
                sample.linearSourceReal(id) ?: return LinearSourceCheck.Declined
            }
        }
    }

internal fun PreparedLinearSource.check(assignment: OpenTheoryAssignment, stop: ExecutionControl): LinearSourceCheck {
    if (assignment is OpenTheoryAssignment.Sampled) return check(assignment.sample, stop)
    if (assignment is OpenTheoryAssignment.Difference) return check(assignment.sample, stop)
    var realAssignment = assignment
    while (realAssignment is OpenTheoryAssignment.Rebuilt) {
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        realAssignment = realAssignment.base
    }
    val realSample = when (realAssignment) {
        is OpenTheoryAssignment.Sampled -> realAssignment.sample
        is OpenTheoryAssignment.Difference -> realAssignment.sample
        else -> null
    }
    return checkColumns(stop) { reference ->
        when {
            Term.isBool(reference) -> {
                val lit = Term.lit(reference)
                val id = Lit.variable(lit)
                if (Lit.evaluate(lit, assignment.boolValue(id))) BigFraction.ONE else BigFraction.ZERO
            }
            Term.isInt(reference) -> {
                BigFraction.of(parseBigInt(assignment.intValue(Term.intVar(reference))), BIG_ONE)
            }
            else -> {
                val id = Term.realVar(reference)
                if (realSample != null) {
                    if (id >= realSample.numRealVars) return LinearSourceCheck.Rejected
                    return@checkColumns realSample.linearSourceReal(id) ?: return LinearSourceCheck.Declined
                }
                val algebraic = realAssignment.algebraicRealValue(id)
                if (algebraic != null) {
                    return@checkColumns algebraic.linearRational() ?: return LinearSourceCheck.Declined
                }
                val text = realAssignment.realValue(id)
                val parts = text.split('/')
                if (parts.size !in 1..2 || parts.any { !it.matches(Regex("-?[0-9]+")) }) {
                    return LinearSourceCheck.Declined
                }
                BigFraction.of(parseBigInt(parts[0]), if (parts.size == 1) BIG_ONE else parseBigInt(parts[1]))
            }
        }
    }
}

private inline fun PreparedLinearSource.checkColumns(
    stop: ExecutionControl,
    coordinate: (reference: Int) -> BigFraction,
): LinearSourceCheck {
    val values = ArrayList<BigFraction>(view.columns.size)
    for (index in 0 until (quadratic?.originalColumnCount ?: view.columns.size)) {
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        values += coordinate(view.columns[index])
    }
    return checkCoordinates(values, stop)
}

private fun PreparedLinearSource.checkCoordinates(
    values: MutableList<BigFraction>,
    stop: ExecutionControl,
): LinearSourceCheck {
    if (view.source.semantics.relaxesFeasibility && !acceptedModelExact) {
        // A numerical solve reports binary64 coordinates, so the check reads the point it reports.
        for (index in values.indices) {
            if (view.source.variableValues[index].integer) continue
            values[index] = BigFraction.ofDouble(values[index].toDouble()) ?: return LinearSourceCheck.Declined
        }
        return checkNumericalSourceWitness(view.source, values, stop, quadratic)
    }
    if (quadratic != null && (quadratic.hasSourceRoot || quadratic.hasSourceAnalyticFunction)) {
        return checkNonlinearSourceWitness(quadratic, values, stop)
    }
    for (definition in quadratic?.definitions.orEmpty()) {
        if (definition.result >= view.source.variableValues.size) break
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        check(definition.result == values.size)
        values += when (definition) {
            is QuadraticSourceDefinition.Product ->
                witnessProduct(values[definition.left], values[definition.right], stop)
                    ?: return LinearSourceCheck.Declined

            is QuadraticSourceDefinition.Affine -> {
                var result = BigFraction.of(definition.constant.numerator, definition.constant.denominator)
                for (term in definition.terms) {
                    val coefficient = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator)
                    val contribution = witnessProduct(coefficient, values[term.column], stop)
                        ?: return LinearSourceCheck.Declined
                    result += contribution
                }
                result
            }

            is QuadraticSourceDefinition.PrincipalRoot -> error("a source witness requires a rational graph")
            is QuadraticSourceDefinition.Exponential, is QuadraticSourceDefinition.Logarithm,
            is QuadraticSourceDefinition.Circular, is QuadraticSourceDefinition.Atan2,
            is QuadraticSourceDefinition.Elementary ->
                return LinearSourceCheck.Declined
            is QuadraticSourceDefinition.Reciprocal -> {
                val value = values[definition.argument]
                if (value.isZero) return LinearSourceCheck.Rejected
                value.reciprocal()
            }

            is QuadraticSourceDefinition.Selection -> {
                val selected = definition.condition.predicateValue(values) {
                    stop.charge(1L)
                    stop()
                } ?: return LinearSourceCheck.Declined
                values[if (selected) definition.whenTrue else definition.whenFalse]
            }

            is QuadraticSourceDefinition.Extremum -> {
                var result = values[definition.operands.first()]
                for (index in 1 until definition.operands.size) {
                    stop.charge(1L)
                    if (stop()) return LinearSourceCheck.Declined
                    val operand = values[definition.operands[index]]
                    if (if (definition.maximum) operand > result else operand < result) result = operand
                }
                result
            }
        }
    }
    return checkLinearSourceWitness(view.source, values, stop, quadratic)
}

private fun witnessProduct(left: BigFraction, right: BigFraction, stop: ExecutionControl): BigFraction? {
    if (left.isZero || right.isZero) return BigFraction.ZERO
    val width = left.numeratorBitLength().toLong() + left.denominatorBitLength() +
        right.numeratorBitLength() + right.denominatorBitLength()
    stop.charge(width)
    if (stop() || width > EXACT_WITNESS_POWER_BITS) return null
    return left * right
}

private fun Sample.linearSourceReal(id: Int): BigFraction? = when {
    exactReals != null -> exactReals[id]
    algebraicReals != null -> algebraicReals[id].linearRational()
    symbolicReals != null -> symbolicReals[id].rational ?: symbolicReals[id].algebraic?.linearRational()
    else -> BigFraction.ofDouble(approximateRealValue(id))
}

internal fun AlgebraicReal.linearRational(): BigFraction? {
    rational?.let { return it }
    val coefficients = definingCoefficients
    return if (coefficients.size == 2 && !coefficients[1].isZero) {
        coefficients[0].negated() * coefficients[1].reciprocal()
    } else {
        null
    }
}
