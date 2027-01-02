package com.eignex.klause.solver.theory
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.polynomial
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.kumulant.core.Concurrency

// A polynomial request composing continuous constraints with finite factors.
internal class PolynomialTheoryRequest(
    val problemOrNull: PolynomialRealProblem?,
    val preparedPlan: PreparedSourcePlan = requireNotNull(problemOrNull).prepareExecutionPlan(),
    val sourcePreparation: PreparedSource? = null,
    val originalPlan: PreparedSourcePlan = preparedPlan,
    val gapTolerance: OptimalityTolerance? = preparedPlan.sourceSemantics?.effective?.optimalityTolerance,
    val independentLayout: IndependentLayout? = null,
) {
    val problem: PolynomialRealProblem
        get() = checkNotNull(problemOrNull) { "numerical polynomial request has no exact formula" }

    val sharedModel: SharedPolynomialModel?
        get() = preparedPlan.execution.polynomial?.completion
            .takeIf {
                preparedPlan.originalSource is Problem ||
                    preparedPlan.originalSource is com.eignex.klause.ir.LinearSourceProblem ||
                    preparedPlan.originalSource is QuadraticSourceProblem
            }
}

internal fun PreparedSourcePlan.polynomialRequest(): PolynomialTheoryRequest {
    val shared = requireNotNull(execution.polynomial).completion
    return PolynomialTheoryRequest(
        shared.serviceOrNull?.let { service ->
            PolynomialRealProblem(
                service.formula,
                service.realCount,
                shared.source.numBoolVars,
                sourceRealCount,
                sourceBoolCount,
                emptyMap(),
                emptyMap(),
                semantics = sourceSemantics ?: shared.source.semantics,
            )
        },
        this,
    )
}

internal fun PolynomialTheoryRequest.resolvedModel(): SharedPolynomialModel =
    requireNotNull(preparedPlan.execution.polynomial) {
        "polynomial request has no prepared completion"
    }.completion

/** Controls for one complete polynomial-real invocation, in native arithmetic units. */
data class PolynomialTheoryParams(
    /** Native arithmetic cap; quadratic execution includes numerical work. Null disables it; zero prevents entry. */
    val maximumWork: Long? = null,
    /** Maximum dense coefficient count; null disables the cap subject to checked dimensions. */
    val maximumDenseCoefficients: Int? = null,
    /** Matrix cell ceiling. Minus one uses automatic admission, and null disables both ceilings. */
    val maximumMatrixCells: Long? = PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
    /** Wall-time token retained separately for the common termination reason. */
    val timeout: ExecutionControl = ExecutionControl.Never,
    /** External cooperative token, forwarding native charges once to its meter. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Finite search, heuristic and neighbourhood controls for theory composition. */
    val strategy: PolynomialStrategyParams = PolynomialStrategyParams(),
) {
    init {
        require(maximumWork == null || maximumWork >= 0)
        require(maximumDenseCoefficients == null || maximumDenseCoefficients > 0)
        require(
            maximumMatrixCells == null || maximumMatrixCells >= 0 ||
                maximumMatrixCells == PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
        )
    }

    internal val polynomialLimits: PolynomialLimits
        get() = PolynomialLimits(maximumDenseCoefficients, maximumMatrixCells)
}

internal fun PolynomialTheoryParams.numericalBudget(concurrent: Boolean): ArithmeticBudget = ArithmeticBudget(
    timeout.withAccounting(cancellation) or cancellation,
    maximumWork,
    if (concurrent) Concurrency.Relaxed else Concurrency.None,
)

internal inline fun PolynomialTheoryParams.stopReason(
    fallback: () -> TerminationReason = { TerminationReason.BudgetExhausted },
): TerminationReason = when {
    timeout() -> TerminationReason.Timeout
    cancellation() -> TerminationReason.Cancelled
    else -> fallback()
}

/** Native arithmetic counters; these units are separate from open-theory work. */
data class PolynomialTheoryStats(
    /** Number of captured projection polynomials. */
    val projectedPolynomials: Long = 0,
    /** Number of sections and sectors visited during lifting. */
    val liftedCells: Long = 0,
    /** Native coefficient, formula and traversal work charged by the theory. */
    val workSpent: Long = 0,
    /** Eligible dyadic base attempts; null when the producer did not supply this observation. */
    val dyadicAttempts: Long? = null,
    /** Complete admitted dyadic bases, before original-source witness checking. */
    val dyadicBases: Long? = null,
    /** Coupled phases stopped at their private native-work boundary, excluding containing stops. */
    val coupledWorkDeclines: Long? = null,
    /** Private work stops during an eligible dyadic attempt before all payloads were extracted. */
    val dyadicPreExtractionDeclines: Long? = null,
) {
    override fun toString(): String {
        val prefix = "PolynomialTheoryStats(projectedPolynomials=$projectedPolynomials, " +
            "liftedCells=$liftedCells, workSpent=$workSpent"
        return if (dyadicAttempts == null && dyadicBases == null && coupledWorkDeclines == null &&
            dyadicPreExtractionDeclines == null
        ) {
            "$prefix)"
        } else {
            "$prefix, dyadicAttempts=$dyadicAttempts, dyadicBases=$dyadicBases, " +
                "coupledWorkDeclines=$coupledWorkDeclines, dyadicPreExtractionDeclines=$dyadicPreExtractionDeclines)"
        }
    }

    override fun hashCode(): Int {
        val native = (31 * projectedPolynomials.hashCode() + liftedCells.hashCode()) * 31 + workSpent.hashCode()
        if (dyadicAttempts == null && dyadicBases == null && coupledWorkDeclines == null &&
            dyadicPreExtractionDeclines == null
        ) {
            return native
        }
        var hash = native
        hash = 31 * hash + (dyadicAttempts?.hashCode() ?: 0)
        hash = 31 * hash + (dyadicBases?.hashCode() ?: 0)
        hash = 31 * hash + (coupledWorkDeclines?.hashCode() ?: 0)
        return 31 * hash + (dyadicPreExtractionDeclines?.hashCode() ?: 0)
    }
}

/** Checked representation resource that prevented completing a polynomial-real invocation. */
enum class PolynomialTheoryResource {
    /** Dense coefficient buffers exceeded the configured count. */
    DenseCoefficients,

    /** A resultant/subresultant matrix exceeded the configured cell count. */
    MatrixCells,

    /** A degree or dimension exceeded the native integer representation. */
    DegreeOverflow,
}

// Common open-theory verdict with separately scoped native polynomial telemetry.
internal data class PolynomialTheoryExecution(
    // The same SAT, UNSAT or UNKNOWN surface used by the other complete open theories.
    val result: OpenTheoryResult,
    // Native polynomial counters, excluding source parsing and frontend publication.
    val stats: PolynomialTheoryStats,
    // Representation resource on an incomplete resource-limited result, otherwise null.
    val resource: PolynomialTheoryResource? = null,
    // Native owner when the exact source's arithmetic work extends beyond polynomial steps.
    val nativeWorkScope: String? = null,
)
