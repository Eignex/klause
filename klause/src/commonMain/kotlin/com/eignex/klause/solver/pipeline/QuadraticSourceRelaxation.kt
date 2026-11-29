package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticInterrupted
import com.eignex.klause.arithmetic.quadratic.QuadraticStop
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.theory.qfnra.PolynomialBooleanCondition
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialIntegerRecession
import com.eignex.klause.theory.qfnra.PolynomialObjectiveResult
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.polynomialPointFixings
import com.eignex.klause.theory.qfnra.preparePolynomialObjectiveImage
import com.eignex.klause.theory.qfnra.tryConvexPolynomialOptimum
import com.eignex.klause.theory.qfnra.tryPolynomialIntegerRecession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.util.numbers.BigFraction

internal sealed interface QuadraticRelaxationResult {
    data class Minimum(
        val assignment: QfNraAssignment,
        val value: AlgebraicReal,
        val attained: Boolean,
        val proof: SourceDerivation,
    ) : QuadraticRelaxationResult
    data class Unbounded(val assignment: QfNraAssignment, val proof: SourceDerivation) : QuadraticRelaxationResult
    data class Infeasible(val condition: PolynomialCondition) : QuadraticRelaxationResult
    data class Unknown(val resource: PolynomialResource? = null) : QuadraticRelaxationResult
}

internal class QuadraticSourceRelaxation(
    private val formula: PolynomialRealFormula,
    private val objective: PolynomialExpression,
    private val boolCount: Int,
    private val numericCount: Int,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
) {
    private val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
    private var operation: ExecutionControl = ExecutionControl.Never
    private fun token(
        parent: ExecutionControl,
        stop: () -> ExecutionControl = { operation },
    ): ExecutionControl = object : ExecutionControl() {
        override val admission get() = parent.admission
        override fun isCancelled(): Boolean = parent() || stop()()
        override val accounting get() = parent.accounting
        override fun deadline() = parent.deadline()?.let { outer ->
            stop().deadline()?.let { inner -> minOf(outer, inner) } ?: outer
        } ?: stop().deadline()
    }
    private val polynomial = token(native.polynomial)
    private val numerical = token(native.numerical)
    val arithmetic = PolynomialArithmetic(polynomial, limits)
    val algebraic = AlgebraicArithmetic(arithmetic)
    private var fixedPoints: Map<Int, BigFraction>? = null

    fun integerRecession(
        condition: PolynomialCondition,
        assignment: QfNraAssignment,
        integers: List<Int>,
        cancellation: ExecutionControl,
    ): PolynomialIntegerRecession? {
        operation = cancellation
        return try {
            val conditioned = condition.apply(formula, boolCount, numericCount, arithmetic::step)
            tryPolynomialIntegerRecession(
                conditioned, objective, assignment, integers, arithmetic,
                QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells),
            )
        } catch (_: QuadraticInterrupted) {
            null
        } catch (_: PolynomialResourceLimit) {
            null
        } finally {
            operation = ExecutionControl.Never
        }
    }

    fun prepare(
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
    ): RetainedArithmeticCursor<QuadraticRelaxationResult> = RetainedArithmeticCursor { own ->
        sequence {
            val polynomial = token(native.polynomial) { cancellation }
            val numerical = token(native.numerical) { cancellation }
            val arithmetic = PolynomialArithmetic(polynomial, limits)
            val algebraic = AlgebraicArithmetic(arithmetic)
            val finished = try {
                arithmetic.step()
                val points = if (proposed.bools.isEmpty()) {
                    fixedPoints ?: polynomialPointFixings(formula, arithmetic::step).also { fixedPoints = it }
                } else polynomialPointFixings(
                    PolynomialBooleanCondition.apply(formula, proposed.bools, arithmetic::step), arithmetic::step,
                )
                val lower = proposed.lower.toMutableMap()
                val upper = proposed.upper.toMutableMap()
                for ((id, value) in points) {
                    arithmetic.step()
                    lower[id] = lower[id]?.let { if (it > value) it else value } ?: value
                    upper[id] = upper[id]?.let { if (it < value) it else value } ?: value
                }
                val condition = PolynomialCondition(proposed.bools, lower, upper)
                if (lower.any { (id, value) ->
                        arithmetic.step()
                        upper[id]?.let { value > it } == true
                    }) {
                    yield(QuadraticRelaxationResult.Infeasible(condition))
                    return@sequence
                }
                val conditioned = condition.apply(formula, boolCount, numericCount, arithmetic::step)
                val convex = try {
                    tryConvexPolynomialOptimum(
                        conditioned, objective, boolCount, numericCount, condition.bools, arithmetic,
                        QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells),
                    )
                } catch (stop: QuadraticInterrupted) {
                    if (stop.reason != QuadraticStop.MATRIX_LIMIT) throw stop
                    null
                }
                if (convex != null) {
                    QuadraticRelaxationResult.Minimum(
                        convex.assignment, algebraic.rational(convex.certificate.bound.value), true,
                        QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition),
                            QuadraticEngineDerivation.Convex(convex)),
                    )
                } else {
                    val image = preparePolynomialObjectiveImage(
                        formula, objective, boolCount, numericCount,
                        QfNraParams(polynomial, polynomialLimits = limits), condition,
                    )
                    own(image)
                    var result = image.next()
                    while (result == null) {
                        yield(null)
                        result = image.next()
                    }
                    own(null)
                    native.observe(result.stats)
                    when (result) {
                        is PolynomialObjectiveResult.Optimum -> QuadraticRelaxationResult.Minimum(
                            result.assignment, result.value, true,
                            QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition),
                                QuadraticEngineDerivation.Image(result.evidence)),
                        )
                        is PolynomialObjectiveResult.Infimum -> QuadraticRelaxationResult.Minimum(
                            result.incumbent, result.value, false,
                            QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition),
                                QuadraticEngineDerivation.Image(result.evidence)),
                        )
                        is PolynomialObjectiveResult.Unbounded -> QuadraticRelaxationResult.Unbounded(
                            result.incumbent,
                            QuadraticEngineDerivation.Both(
                                QuadraticEngineDerivation.Condition(condition),
                                QuadraticEngineDerivation.Image(result.evidence),
                            ),
                        )
                        is PolynomialObjectiveResult.Infeasible -> QuadraticRelaxationResult.Infeasible(condition)
                        is PolynomialObjectiveResult.Unknown -> QuadraticRelaxationResult.Unknown(result.resource)
                    }
                }
            } catch (_: PolynomialInterrupted) {
                QuadraticRelaxationResult.Unknown()
            } catch (stop: PolynomialResourceLimit) {
                QuadraticRelaxationResult.Unknown(stop.resource)
            } catch (_: QuadraticInterrupted) {
                QuadraticRelaxationResult.Unknown()
            }
            yield(finished)
        }.iterator()
    }
}
