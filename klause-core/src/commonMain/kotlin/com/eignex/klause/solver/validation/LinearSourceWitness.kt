package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealValue
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class CheckedSymbolicObjective(val value: ExactRealValue, val bounds: RationalEnclosure)

@InternalKlauseApi
class CheckedLogisticSourceRay(val base: LinearSourceWitness, val anchor: DoubleArray)

/** Checked declaration-order coordinates and their original source objective value. */
class LinearSourceWitness @InternalKlauseApi constructor(
    /** Affine portion of the source whose original rows and tolerance accepted this point. */
    val source: LinearSourceProblem,
    values: List<BigFraction>,
    /** Rational original-unit objective value, or null for satisfaction or a nonrational value. */
    val objective: BigFraction?,
    /** Whether every original bound and active row was verified without tolerance. */
    val exact: Boolean,
    /**
     * Upper bound in source units on the largest miss of an original bound or active relation. Zero exactly when
     * [exact]. Rows accept a point within the absolute tolerance of their equilibrated scale, so this amount can
     * exceed the absolute tolerance on a row of large coefficients.
     */
    val violation: BigFraction,
    /**
     * Power-of-two exponent `p(i)` of each original row `i` whose reported miss can exceed the absolute tolerance, by
     * row order. Row `i` reads the absolute tolerance on `2^p(i)` times the row, so it admits `absolute * 2^-p(i)` in
     * source units; every row absent here is within the absolute tolerance as written. Empty when [exact].
     */
    val scaledRowExponents: Map<Int, Int>,
    /** Captured quadratic source, when the checked point belongs to one. */
    val quadraticSource: QuadraticSourceProblem? = null,
    /** Exact nonrational original-unit objective value, when one was checked. */
    val algebraicObjective: AlgebraicReal? = null,
    @InternalKlauseApi
    val symbolicObjective: CheckedSymbolicObjective? = null,
) {
    private val coordinates = values.toList()

    /** Independent coordinate container in original declaration order. */
    val values: List<BigFraction> get() = coordinates.take(source.variableValues.size)

    /** Checked original-unit objective in its exact source representation. */
    val checkedObjective: SourceValue? get() = symbolicObjective?.let { SourceValue.Symbolic(it.value) }
        ?: algebraicObjective?.let { SourceValue.Algebraic(it) }
        ?: objective?.let { SourceValue.Rational(it) }

    @InternalKlauseApi
    val nonrationalObjectiveBounds: RationalEnclosure?
        get() = symbolicObjective?.bounds ?: algebraicObjective?.let { RationalEnclosure(it.lowerBound, it.upperBound) }

    // An original or lifted coordinate; null when the check kept no value of a lifted one.
    @InternalKlauseApi
    fun evaluatedCoordinate(id: Int): BigFraction? = coordinates.getOrNull(id)
}
