package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.QuadraticPublicationObserver
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import kotlin.coroutines.cancellation.CancellationException

internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
): QuadraticOptimizationExecution = minimize(request, objective, params, engine, sense, 1)

internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
): QuadraticOptimizationExecution = minimize(request, objective, params, engine, sense, cores, null)

// Observe verified exact source incumbents in their invocation publication order.
internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
): QuadraticOptimizationExecution = minimize(
    request, objective, params, engine, sense, cores, onAccepted, BnbTuning.DEFAULT,
)

internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
    bnbTuning: BnbTuning,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): QuadraticOptimizationExecution = optimizeQuadratic(
    request, objective, params, engine, sense, cores, onAccepted, bnbTuning, backtrackTuning, lpEngineTuning,
)

internal fun optimizeQuadratic(
    request: PolynomialTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): QuadraticOptimizationExecution {
    require(cores > 0)
    val native = QuadraticNativeScope(params, concurrent = cores > 1 && engine != FiniteEngine.FIXED)
    var acceptedSource: ReconstructedPolynomialIncumbent? = null
    val publication = QuadraticPublicationObserver { accepted ->
        request.reconstructSource(accepted.incumbent, params, native.polynomial, bnbTuning, lpEngineTuning)
            ?.let { point ->
                val source = if (point === accepted.incumbent) accepted else accepted.copy(incumbent = point)
                acceptedSource = ReconstructedPolynomialIncumbent(accepted.incumbent.sample, source)
                onAccepted?.invoke(source)
            }
    }
    return publication.execute {
        var result: QuadraticOptimizationResult = QuadraticOptimizationResult.Unknown(
            null, native.reason(), sense, SolveStats.EMPTY,
        )
        if (!native.stopped) {
            val model = request.resolvedModel()
            for (term in objective.terms) {
                for (variable in listOfNotNull(term.first, term.second)) {
                    require(when (variable) {
                        is QuadraticVariable.Bool -> variable.id.index < request.problem.sourceBoolCount
                        is QuadraticVariable.Int -> variable.id.index < model.source.numIntVars
                        is QuadraticVariable.Real -> variable.id.index < request.problem.sourceRealCount
                    }) { "quadratic objective coordinate out of source range" }
                }
            }
            result = try {
                QuadraticStrategyAdapters(request, model, objective, sense, params, native, engine, cores,
                    publication, bnbTuning, backtrackTuning, lpEngineTuning).execute()
            } catch (_: CancellationException) {
                QuadraticOptimizationResult.Unknown(null, native.reason(), sense, SolveStats.EMPTY)
            }
        }
        QuadraticOptimizationExecution(
            request.publishSource(result, params, native.polynomial, acceptedSource, bnbTuning, lpEngineTuning),
            native.polynomialStats, native.numericalWork, native.work,
            if (result is QuadraticOptimizationResult.Unknown || result is QuadraticOptimizationResult.BestFound) {
                native.declinedResource
            } else native.resource,
        ).also { it.retainPublication(acceptedSource?.source) }
    }.withSourceSemantics(request.preparedPlan.sourceSemantics)
}
