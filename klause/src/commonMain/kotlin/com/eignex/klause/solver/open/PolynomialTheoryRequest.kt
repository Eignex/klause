package com.eignex.klause.solver.open

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.polynomial
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.util.ExecutionControl

/** A polynomial request composing exact continuous constraints with finite factors. */
class PolynomialTheoryRequest internal constructor(
    /** Original source identities and polynomial formula. */
    val problem: PolynomialRealProblem,
    /** Shared source ownership and exact completion used by every strategy. */
    val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
    internal val sourcePreparation: PreparedSource? = null,
    internal val originalPlan: PreparedSourcePlan = preparedPlan,
    internal val gapTolerance: OptimalityTolerance? = preparedPlan.sourceSemantics?.effective?.optimalityTolerance,
    internal val independentLayout: IndependentLayout? = null,
) {
    internal val sharedModel: SharedPolynomialModel?
        get() = preparedPlan.execution.polynomial?.completion
            .takeIf {
                preparedPlan.originalSource is Problem ||
                    preparedPlan.originalSource is com.eignex.klause.ir.LinearSourceProblem ||
                    preparedPlan.originalSource is QuadraticSourceProblem
            }
}

/** Select the complete polynomial-real theory without materializing finite domains. */
fun PolynomialRealProblem.pipelineRequest(): PolynomialTheoryRequest = PolynomialTheoryRequest(this)

/**
 * Select exact polynomial completion for this shared model.
 * Integer columns require finite source domains; every continuous factor must have an exact encoding.
 */
fun Problem.pipelineRequest(): PolynomialTheoryRequest {
    val plan = preparePolynomialExecutionPlan()
    require(plan.execution is PreparedExecution.Polynomial) {
        "the shared polynomial pipeline requires finite integers and exactly encodable continuous factors"
    }
    return plan.polynomialRequest()
}

internal fun PreparedSourcePlan.polynomialRequest(): PolynomialTheoryRequest {
    val shared = requireNotNull(execution.polynomial).completion
    return PolynomialTheoryRequest(
        PolynomialRealProblem(
            shared.service.formula,
            shared.service.realCount,
            shared.source.numBoolVars,
            sourceRealCount,
            sourceBoolCount,
            emptyMap(),
            emptyMap(),
            semantics = sourceSemantics ?: shared.source.semantics,
        ),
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
    val maximumDenseCoefficients: Int? = 65536,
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

/** Common open-theory verdict with separately scoped native polynomial telemetry. */
data class PolynomialTheoryExecution(
    /** The same SAT, UNSAT or UNKNOWN surface used by the other complete open theories. */
    val result: OpenTheoryResult,
    /** Native polynomial counters, excluding source parsing and frontend publication. */
    val stats: PolynomialTheoryStats,
    /** Representation resource on an incomplete resource-limited result, otherwise null. */
    val resource: PolynomialTheoryResource? = null,
    /** Native owner when the exact source's arithmetic work extends beyond polynomial steps. */
    val nativeWorkScope: String? = null,
    /** Required representation decline reported by that native owner, otherwise null. */
    val nativeResource: String? = null,
)

/** Finite-objective optimization with exact polynomial witnesses and separately scoped theory work. */
data class PolynomialOptimizationExecution(
    /** The strategy's incumbent or proof verdict. */
    val result: MinimizeResult,
    /** Native polynomial counters over every conditioned check. */
    val stats: PolynomialTheoryStats,
)
