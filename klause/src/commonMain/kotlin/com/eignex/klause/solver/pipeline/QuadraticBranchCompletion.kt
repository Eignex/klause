package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticInterrupted
import com.eignex.klause.arithmetic.quadratic.QuadraticStop
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.objective.polynomialFor
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.theory.qfnra.PolynomialBooleanCondition
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialObjectiveResult
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.polynomialPointFixings
import com.eignex.klause.theory.qfnra.preparePolynomialObjectiveImage
import com.eignex.klause.theory.qfnra.tryConvexPolynomialOptimum
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

internal sealed interface QuadraticBranchResult {
    data class Optimal(
        val incumbent: QuadraticIncumbent, val limit: AlgebraicReal, val proof: SourceDerivation,
    ) : QuadraticBranchResult
    data class Limit(
        val incumbent: QuadraticIncumbent, val limit: AlgebraicReal, val proof: SourceDerivation,
    ) : QuadraticBranchResult
    data class Unbounded(val incumbent: QuadraticIncumbent, val proof: SourceDerivation) : QuadraticBranchResult
    data class Infeasible(val proof: SourceDerivation) : QuadraticBranchResult
    data object Unknown : QuadraticBranchResult
}

internal class QuadraticBranchCompletion(
    private val request: PolynomialTheoryRequest,
    private val model: SharedPolynomialModel,
    private val objective: QuadraticObjectiveSpec,
    private val sense: ObjectiveSense,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
) {
    private val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
    private val arithmetic = PolynomialArithmetic(native.polynomial, limits)
    val algebraic = AlgebraicArithmetic(arithmetic)
    private var fixedPoints: Map<Int, BigFraction>? = null

    fun pointFixings(step: () -> Unit = arithmetic::step): Map<Int, BigFraction> =
        fixedPoints ?: polynomialPointFixings(model.service.formula, step).also { fixedPoints = it }

    fun conditionedPointFixings(
        bools: Map<Int, Boolean>, step: () -> Unit = arithmetic::step,
    ): Map<Int, BigFraction> = if (bools.isEmpty()) pointFixings(step) else polynomialPointFixings(
        PolynomialBooleanCondition.apply(model.service.formula, bools, step), step,
    )

    fun check(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): QuadraticBranchResult = prepare(finite, proposed, cancellation).finish()

    fun prepare(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
    ): RetainedArithmeticCursor<QuadraticBranchResult> = RetainedArithmeticCursor { own ->
        sequence {
            fun token(parent: ExecutionControl): ExecutionControl = object : ExecutionControl(parent) {
                override fun isCancelled(): Boolean = parent() || cancellation()
                override fun deadline() = parent.deadline()?.let { outer ->
                    cancellation.deadline()?.let { inner -> minOf(outer, inner) } ?: outer
                } ?: cancellation.deadline()
            }
            val polynomial = token(native.polynomial)
            val numerical = token(native.numerical)
            val arithmetic = PolynomialArithmetic(polynomial, limits)
            val algebraic = AlgebraicArithmetic(arithmetic)
            val finished = try {
                arithmetic.step()
                val lower = proposed.lower.toMutableMap()
                val upper = proposed.upper.toMutableMap()
                for ((id, value) in conditionedPointFixings(proposed.bools, arithmetic::step)) {
                    arithmetic.step()
                    lower[id] = lower[id]?.let { if (it > value) it else value } ?: value
                    upper[id] = upper[id]?.let { if (it < value) it else value } ?: value
                }
                val condition = PolynomialCondition(proposed.bools, lower, upper)
                if (lower.any { (id, value) ->
                        arithmetic.step()
                        upper[id]?.let { value > it } == true
                    }
                ) {
                    arithmetic.step()
                    yield(QuadraticBranchResult.Infeasible(QuadraticEngineDerivation.Condition(condition)))
                    return@sequence
                }
                val expression = objective.polynomialFor(finite).let {
                    if (sense == ObjectiveSense.MINIMIZE) it else PolynomialExpression.Product(listOf(
                        PolynomialExpression.Constant.of(bigIntOf(-1)), it,
                    ))
                }
                val formula = condition.apply(
                    model.service.formula, model.service.boolCount, model.service.realCount, arithmetic::step,
                )
                val convex = try {
                    tryConvexPolynomialOptimum(
                        formula, expression, model.service.boolCount, model.service.realCount, condition.bools,
                        arithmetic, QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells),
                    )
                } catch (stop: QuadraticInterrupted) {
                    if (stop.reason != QuadraticStop.MATRIX_LIMIT) throw stop
                    null
                }
                if (convex != null) {
                    val point = capture(convex.assignment, finite, algebraic)
                    arithmetic.step()
                    QuadraticBranchResult.Optimal(point, point.value, QuadraticEngineDerivation.Both(
                        QuadraticEngineDerivation.Condition(condition), QuadraticEngineDerivation.Convex(convex),
                    ))
                } else {
                    val image = preparePolynomialObjectiveImage(
                        model.service.formula, expression, model.service.boolCount, model.service.realCount,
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
                        is PolynomialObjectiveResult.Optimum -> QuadraticBranchResult.Optimal(
                            capture(result.assignment, finite, algebraic), sourceValue(result.value, algebraic),
                            QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition),
                                QuadraticEngineDerivation.Image(result.evidence)),
                        )
                        is PolynomialObjectiveResult.Infimum -> QuadraticBranchResult.Limit(
                            capture(result.incumbent, finite, algebraic), sourceValue(result.value, algebraic),
                            QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition),
                                QuadraticEngineDerivation.Image(result.evidence)),
                        )
                        is PolynomialObjectiveResult.Unbounded -> QuadraticBranchResult.Unbounded(
                            capture(result.incumbent, finite, algebraic),
                            QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition),
                                QuadraticEngineDerivation.Image(result.evidence)),
                        )
                        is PolynomialObjectiveResult.Infeasible -> QuadraticBranchResult.Infeasible(
                            QuadraticEngineDerivation.Condition(condition),
                        )
                        is PolynomialObjectiveResult.Unknown -> {
                            result.resource?.let(native::decline)
                            QuadraticBranchResult.Unknown
                        }
                    }
                }
            } catch (_: PolynomialInterrupted) {
                QuadraticBranchResult.Unknown
            } catch (stop: PolynomialResourceLimit) {
                native.decline(stop.resource)
                QuadraticBranchResult.Unknown
            } catch (_: QuadraticInterrupted) {
                QuadraticBranchResult.Unknown
            }
            yield(finished)
        }.iterator()
    }

    private fun sourceValue(value: AlgebraicReal, algebraic: AlgebraicArithmetic): AlgebraicReal =
        if (sense == ObjectiveSense.MINIMIZE) value else algebraic.negate(value)

    private fun capture(
        assignment: QfNraAssignment, finite: Sample, algebraic: AlgebraicArithmetic,
    ): QuadraticIncumbent {
        val full = model.capture(assignment, finite.bools, finite.ints)
        val sample = if (request.sharedModel != null) full else Sample(
            BooleanArray(request.problem.sourceBoolCount) { full.boolValue(it) }, full.ints,
            DoubleArray(request.problem.sourceRealCount) { full.approximateRealValue(it) },
            algebraicReals = requireNotNull(full.algebraicReals).take(request.problem.sourceRealCount),
        )
        val value = objective.evaluateExact(sample, algebraic)
        algebraic.arithmetic.step()
        return QuadraticIncumbent(sample, value)
    }
}
