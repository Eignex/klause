package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact

internal class AffineObjective(private val source: LinearObjective, private val cancellation: ExecutionControl) {
    private val coefficients = MutableIntLongMap()
    private var constant = source.constant
    private var changed = false
    var interrupted = false
        private set

    init {
        for (variable in source.intCoefficientValues.indices) {
            if (variable and 63 == 0) {
                cancellation.charge(64L)
                if (cancellation()) {
                    interrupted = true
                    break
                }
            }
            val coefficient = source.intCoefficientValues[variable]
            if (coefficient != 0L) coefficients.put(variable, coefficient)
        }
    }

    fun permits(row: MatrixRow.LongRow, pivot: Int): Boolean {
        val variable = Term.intVar(row.refs[pivot])
        if (!coefficients.containsKey(variable)) return true
        if (row.size != 2) return false
        val coefficient = row.coeffs[pivot]
        if (coefficient == 0L || coefficient == Long.MIN_VALUE || row.coeffs[1 - pivot] != -coefficient) return false
        val bound = row.lower
        if (bound % coefficient != 0L || (bound == Long.MIN_VALUE && coefficient == -1L)) return false
        return substitution(variable, Term.intVar(row.refs[1 - pivot]), bound / coefficient) != null
    }

    fun substitute(candidate: AffineSingletons.AffineCandidate): (() -> Unit)? {
        if (!coefficients.containsKey(candidate.x)) return {}
        if (candidate.termVars.size != 1 || candidate.termCoeffs[0] != 1L) return null
        return substitution(candidate.x, candidate.termVars[0], candidate.constTerm)
    }

    private fun substitution(variable: Int, partner: Int, offset: Long): (() -> Unit)? {
        val coefficient = coefficients.getOrDefault(variable, 0L)
        if (coefficient == 0L) return {}
        return try {
            val nextCoefficient = addExact(coefficients.getOrDefault(partner, 0L), coefficient)
            val nextConstant = addExact(constant, mulExact(coefficient, offset))
            if (nextCoefficient == Long.MIN_VALUE || nextConstant == Long.MIN_VALUE) return null
            val commit: () -> Unit = {
                coefficients.remove(variable)
                if (nextCoefficient == 0L) coefficients.remove(partner) else coefficients.put(partner, nextCoefficient)
                constant = nextConstant
                changed = true
            }
            commit
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    fun protectRemaining(protected: IntHashSet) {
        coefficients.forEach { variable, _ -> protected.add(variable) }
    }

    fun result(): LinearObjective? {
        if (!changed) return null
        var size = source.intCoefficientValues.size
        coefficients.forEach { variable, _ -> size = maxOf(size, variable + 1) }
        cancellation.charge(size.toLong())
        val values = LongArray(size)
        coefficients.forEach { variable, coefficient -> values[variable] = coefficient }
        return source.copy(intCoefficients = values, constant = constant)
    }
}
