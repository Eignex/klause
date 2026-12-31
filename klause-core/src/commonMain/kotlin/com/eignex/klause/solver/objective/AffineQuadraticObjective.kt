package com.eignex.klause.solver.objective

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.semantic
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

/**
 * Capture this affine objective in the exact quadratic source representation.
 * Real coefficients retain their declared binary64 values; nonfinite coefficients are rejected.
 * Boolean terms denote true source coordinates. Objective direction belongs to the invocation.
 */
fun LinearObjective.toQuadraticObjectiveSpec(): QuadraticObjectiveSpec {
    val terms = buildList {
        boolWeightValues.forEachIndexed { id, weight ->
            if (weight != 0L) add(QuadraticObjectiveTerm(
                SemanticRational.ofLong(weight), QuadraticVariable.Bool(SourceBoolId(id)),
            ))
        }
        intCoefficientValues.forEachIndexed { id, coefficient ->
            if (coefficient != 0L) add(QuadraticObjectiveTerm(
                SemanticRational.ofLong(coefficient), QuadraticVariable.Int(SourceIntId(id)),
            ))
        }
        realCoefficientValues.forEachIndexed { id, coefficient ->
            val exact = requireNotNull(BigFraction.ofDouble(coefficient)) {
                "affine objective requires finite real coefficients"
            }
            if (exact != BigFraction.ZERO) add(QuadraticObjectiveTerm(
                exact.semantic(), QuadraticVariable.Real(SourceRealId(id)),
            ))
        }
    }
    val native = QuadraticObjectiveSpec(terms, SemanticRational.ofLong(constant))
    val pairing = sourcePairing ?: return native
    val original = pairing.original(this)
    require(original == native) { "private compiled objectives require CompiledSchema.sourceObjective" }
    return original
}

/** Capture lowered affine coefficients without changing source namespaces or binary64 authority. */
fun LinearObjectiveSpec.toQuadraticObjectiveSpec(): QuadraticObjectiveSpec =
    toLinearObjective().toQuadraticObjectiveSpec()

// The affine objective equal to this one, or null when a term is quadratic or a summed coefficient does not fit its
// native width exactly.
@InternalKlauseApi
inline fun QuadraticObjectiveSpec.affineObjectiveOrNull(
    numBools: Int,
    numInts: Int,
    numReals: Int,
    onTerm: () -> Unit = {},
): LinearObjectiveSpec? {
    if (constant.denominator != BIG_ONE || !constant.numerator.fitsLong()) return null
    val booleans = LongArray(numBools)
    val integers = LongArray(numInts)
    val reals = DoubleArray(numReals)
    val coefficients = LinkedHashMap<QuadraticVariable, BigFraction>()
    for (term in terms) {
        onTerm()
        if (term.second != null) return null
        coefficients[term.first] = (coefficients[term.first] ?: BigFraction.ZERO) + term.coefficient.fraction()
    }
    for ((variable, coefficient) in coefficients) {
        onTerm()
        when (variable) {
            is QuadraticVariable.Bool ->
                booleans[variable.id.index] = coefficient.toLongExactOrNull() ?: return null
            is QuadraticVariable.Int ->
                integers[variable.id.index] = coefficient.toLongExactOrNull() ?: return null
            is QuadraticVariable.Real ->
                reals[variable.id.index] = coefficient.toDoubleExactOrNull() ?: return null
        }
    }
    return LinearObjectiveSpec(booleans, integers, constant.numerator.toLongExact(), reals)
}
