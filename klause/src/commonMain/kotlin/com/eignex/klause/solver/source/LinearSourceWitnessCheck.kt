package com.eignex.klause.solver.source

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.exactRational
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.solver.validation.checkNonlinearSourceWitness
import com.eignex.klause.solver.validation.checkNumericalSourceWitness
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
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
                BigFraction.ofInteger(sample.exactIntValue(id))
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
    var realAssignment = assignment
    while (realAssignment is OpenTheoryAssignment.Rebuilt) {
        if (stop.stoppedAfter()) return LinearSourceCheck.Declined
        realAssignment = realAssignment.base
    }
    val realSample = (realAssignment as? OpenTheoryAssignment.Sampled)?.sample
    return checkColumns(stop) { reference ->
        when {
            Term.isBool(reference) -> {
                val lit = Term.lit(reference)
                val id = Lit.variable(lit)
                if (Lit.evaluate(lit, assignment.boolValue(id))) BigFraction.ONE else BigFraction.ZERO
            }
            Term.isInt(reference) -> {
                BigFraction.ofInteger(parseBigInt(assignment.intValue(Term.intVar(reference))))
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
                exactRational(text)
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
        if (stop.stoppedAfter()) return LinearSourceCheck.Declined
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
    return checkLinearSourceWitness(view.source, values, stop, quadratic)
}

private fun Sample.linearSourceReal(id: Int): BigFraction? {
    val exact = exactReals
    if (exact != null) return exact[id]
    val algebraic = algebraicReals
    if (algebraic != null) return algebraic[id].linearRational()
    val symbolic = symbolicReals
    if (symbolic != null) return symbolic[id].rational ?: symbolic[id].algebraic?.linearRational()
    return BigFraction.ofDouble(approximateRealValue(id))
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
