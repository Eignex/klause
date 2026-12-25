package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.objective.polynomialFor
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.theory.qfnra.PolynomialBooleanCondition
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.polynomialPointFixings
import com.eignex.klause.util.AlgebraicReal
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
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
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
    ): RetainedArithmeticCursor<QuadraticBranchResult> {
        fun token(parent: ExecutionControl): ExecutionControl = object : ExecutionControl(parent) {
            override fun isCancelled(): Boolean = parent() || cancellation()
            override fun deadline() = parent.deadline()?.let { outer ->
                cancellation.deadline()?.let { inner -> minOf(outer, inner) } ?: outer
            } ?: cancellation.deadline()
        }
        val expression = objective.polynomialFor(finite).let {
            if (sense == ObjectiveSense.MINIMIZE) it else PolynomialExpression.Product(listOf(
                PolynomialExpression.Constant.of(bigIntOf(-1)), it,
            ))
        }
        return boundQuadraticCondition(
            model.service.formula, expression, model.service.boolCount, model.service.realCount, proposed, limits,
            native, token(native.polynomial), token(native.numerical),
            { step -> conditionedPointFixings(proposed.bools, step) },
            bnbTuning = bnbTuning,
            lpEngineTuning = lpEngineTuning,
        ) { result, searched, algebraic ->
            when (result) {
                is QuadraticRelaxationResult.Minimum -> {
                    val point = capture(result.assignment, finite, algebraic)
                    val limit = if (searched) sourceValue(result.value, algebraic) else point.value
                    if (result.attained) QuadraticBranchResult.Optimal(point, limit, result.proof)
                    else QuadraticBranchResult.Limit(point, limit, result.proof)
                }
                is QuadraticRelaxationResult.Unbounded ->
                    QuadraticBranchResult.Unbounded(capture(result.assignment, finite, algebraic), result.proof)
                is QuadraticRelaxationResult.Infeasible -> {
                    if (!searched) algebraic.arithmetic.step()
                    QuadraticBranchResult.Infeasible(QuadraticEngineDerivation.Condition(result.condition))
                }
                is QuadraticRelaxationResult.Unknown -> {
                    result.resource?.let(native::decline)
                    QuadraticBranchResult.Unknown
                }
            }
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
