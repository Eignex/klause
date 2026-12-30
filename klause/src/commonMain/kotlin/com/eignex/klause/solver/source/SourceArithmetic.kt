package com.eignex.klause.solver.source

import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.validation.readsToleranceSlack

/** Arithmetic that decides a selected source, chosen once together with its route. */
enum class SourceArithmetic {
    /** Every verdict is decided in exact arithmetic. */
    EXACT,

    /** Floating-point engines decide the source within its declared tolerances. */
    NUMERICAL,

    /** The source accepts points within a tolerance that its route cannot decide, so it stays undecided. */
    UNSUPPORTED,
}

internal fun sourceArithmetic(
    request: SourceSetupRequest,
    route: SourceProblemRoute,
    linearSource: PreparedLinearSource?,
    factorQuadratic: PreparedFactorQuadratic? = null,
): SourceArithmetic {
    // A requested tolerance envelope states the accepted points as an exact model of its own.
    val envelope = linearSource?.acceptedModelExact == true
    val tolerant = request.source.semantics.relaxesFeasibility && !envelope
    return when (route) {
        is SourceProblemRoute.Finite, SourceProblemRoute.Refuted ->
            if (tolerant) SourceArithmetic.NUMERICAL else SourceArithmetic.EXACT

        is SourceProblemRoute.OpenTheory -> when {
            tolerant && request.source.semantics.effective.format.hasNumericalOpenSearch -> SourceArithmetic.NUMERICAL

            (linearSource?.view?.model ?: request.source.factorProblem)?.readsToleranceSlack() == true ->
                SourceArithmetic.UNSUPPORTED

            else -> SourceArithmetic.EXACT
        }

        // The working model carries no slack where integer rounding has already consumed it.
        is SourceProblemRoute.Polynomial -> when (route.form) {
            PolynomialRouteForm.FACTOR_MODEL ->
                if (!envelope && route.request.resolvedModel().source.semantics.relaxesFeasibility) {
                    SourceArithmetic.NUMERICAL
                } else {
                    SourceArithmetic.EXACT
                }

            PolynomialRouteForm.EXACT_OBJECTIVE, PolynomialRouteForm.ATTACHED_FORMULA -> exactOnly(tolerant)
        }

        is SourceProblemRoute.IntegerPolynomial -> when {
            request.operation == ExecutionOperation.SATISFY -> route.request.satisfactionArithmetic
            tolerant && (request.objective != null || linearSource?.objective != null || factorQuadratic != null) &&
                route.request.numericalProjection != null -> SourceArithmetic.NUMERICAL
            else -> exactOnly(tolerant)
        }

        is SourceProblemRoute.UnsupportedOpen, is SourceProblemRoute.Functions, is SourceProblemRoute.NativeSession,
        is SourceProblemRoute.Declined ->
            exactOnly(tolerant)
    }
}

private fun exactOnly(tolerant: Boolean): SourceArithmetic =
    if (tolerant) SourceArithmetic.UNSUPPORTED else SourceArithmetic.EXACT

private val SourceFormat.hasNumericalOpenSearch: Boolean
    get() = hasLinearTextTolerance || this == SourceFormat.FLATZINC

// A satisfaction search answers from inside its engine when it cannot take a numerical shape.
internal val NonlinearIntegerTheoryRequest.satisfactionArithmetic: SourceArithmetic
    get() = if (preparedPlan.sourceSemantics?.relaxesFeasibility == true) {
        SourceArithmetic.NUMERICAL
    } else {
        SourceArithmetic.EXACT
    }

// The projection a numerical search covers with floating-point boxes, or null when the source has no such search.
internal val NonlinearIntegerTheoryRequest.numericalProjection: FactorPolynomialProjection?
    get() = (preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection?.takeIf {
        it.original.semantics.relaxesFeasibility
    }
