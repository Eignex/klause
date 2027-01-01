package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.objective.polynomialFor
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialObjectiveResult
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.RetainedArithmeticCursor
import com.eignex.util.numbers.bigIntOf

internal sealed interface QuadraticBranchResult {
    data class Optimal(val incumbent: QuadraticIncumbent, val limit: AlgebraicReal) : QuadraticBranchResult
    data class Limit(val incumbent: QuadraticIncumbent, val limit: AlgebraicReal) : QuadraticBranchResult
    data class Unbounded(val incumbent: QuadraticIncumbent) : QuadraticBranchResult
    data object Infeasible : QuadraticBranchResult
    data object Unknown : QuadraticBranchResult
}

internal class QuadraticBranchCompletion(
    private val request: PolynomialTheoryRequest,
    private val model: SharedPolynomialModel,
    private val objective: QuadraticObjectiveSpec,
    private val sense: ObjectiveSense,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val limits = params.polynomialLimits
    private val arithmetic = PolynomialArithmetic(native.polynomial, limits)
    val algebraic = AlgebraicArithmetic(arithmetic)
    val pointFixings = PolynomialPointFixings(model.service.formula)

    private val isPureDiscreteTrivial: Boolean =
        model.service.realCount == 0 && model.service.formula == PolynomialRealFormula.Constant(true)

    fun check(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): QuadraticBranchResult = prepare(finite, proposed, cancellation).finish()

    fun prepare(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
        onFeasible: ((QuadraticIncumbent) -> Unit)? = null,
        feasibilityOnly: Boolean = false,
    ): RetainedArithmeticCursor<QuadraticBranchResult> {
        if (isPureDiscreteTrivial && proposed.lower.isEmpty() && proposed.upper.isEmpty()) {
            return RetainedArithmeticCursor {
                sequence { yield(evaluatePureDiscrete(finite, cancellation)) }.iterator()
            }
        }
        val expression = objective.polynomialFor(finite).let {
            if (sense == ObjectiveSense.MINIMIZE) it else PolynomialExpression.Product(listOf(
                PolynomialExpression.Constant.of(bigIntOf(-1)), it,
            ))
        }
        val stop = JoinedStop(native.polynomial) { cancellation }
        return boundQuadraticCondition(
            model.service.formula, expression, model.service.boolCount, model.service.realCount, proposed, limits,
            native, stop, JoinedStop(native.numerical) { cancellation },
            pointFixings,
            tuning = tuning,
            onFeasible = onFeasible?.let { publish ->
                { assignment ->
                    val localAlgebraic = AlgebraicArithmetic(PolynomialArithmetic(stop, limits))
                    publish(capture(assignment, finite, localAlgebraic))
                }
            },
            feasibilityOnly = feasibilityOnly,
        ) { result, searched, algebraic ->
            when (result) {
                is PolynomialObjectiveResult.Minimum -> {
                    val point = capture(result.assignment, finite, algebraic)
                    val limit = if (searched) sourceValue(result.value, algebraic) else point.value
                    if (result.attained) QuadraticBranchResult.Optimal(point, limit)
                    else QuadraticBranchResult.Limit(point, limit)
                }
                is PolynomialObjectiveResult.Unbounded ->
                    QuadraticBranchResult.Unbounded(capture(result.assignment, finite, algebraic))
                is PolynomialObjectiveResult.Infeasible -> {
                    if (!searched) algebraic.arithmetic.step()
                    QuadraticBranchResult.Infeasible
                }
                is PolynomialObjectiveResult.Unknown -> {
                    result.resource?.let(native::decline)
                    QuadraticBranchResult.Unknown
                }
            }
        }
    }

    private fun evaluatePureDiscrete(
        finite: Sample,
        cancellation: ExecutionControl,
    ): QuadraticBranchResult {
        val localArithmetic = PolynomialArithmetic(JoinedStop(native.polynomial) { cancellation }, limits)
        val localAlgebraic = AlgebraicArithmetic(localArithmetic)
        return try {
            localArithmetic.step()
            val point = capture(QfNraAssignment(finite.bools, emptyList()), finite, localAlgebraic)
            QuadraticBranchResult.Optimal(point, point.value)
        } catch (_: PolynomialInterrupted) {
            QuadraticBranchResult.Unknown
        } catch (stop: PolynomialResourceLimit) {
            native.decline(stop.resource)
            QuadraticBranchResult.Unknown
        }
    }

    private fun sourceValue(value: AlgebraicReal, algebraic: AlgebraicArithmetic): AlgebraicReal =
        if (sense == ObjectiveSense.MINIMIZE) value else algebraic.negate(value)

    private fun capture(
        assignment: QfNraAssignment, finite: Sample, algebraic: AlgebraicArithmetic,
    ): QuadraticIncumbent {
        val full = model.capture(assignment, finite.bools, finite.ints)
        val sample = if (request.sharedModel != null) full else request.capture(full)
        val value = objective.evaluateExact(sample, algebraic)
        algebraic.arithmetic.step()
        return QuadraticIncumbent(sample, value)
    }
}
