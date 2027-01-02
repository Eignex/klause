package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.solver.theory.QuadraticIncumbentPublication
import com.eignex.klause.solver.theory.QuadraticOptimizationExecution
import com.eignex.klause.solver.theory.QuadraticPublicationObserver
import com.eignex.klause.solver.theory.resolvedModel
import com.eignex.klause.solver.theory.withSourceSemantics
import com.eignex.klause.source.SourceSolveArm
import com.eignex.klause.stats.SolveStats
import kotlin.coroutines.cancellation.CancellationException

// `onAccepted` observes verified exact source incumbents in publication order.
internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    cores: Int = 1,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: List<SourceSolveArm> = emptyList(),
): QuadraticOptimizationExecution {
    require(cores > 0)
    val native = QuadraticNativeScope(params, concurrent = cores > 1 && engine != FiniteEngine.FIXED)
    var acceptedSource: ReconstructedPolynomialIncumbent? = null
    val publication = QuadraticPublicationObserver { accepted ->
        request.reconstructSource(accepted.incumbent, params, native.polynomial, tuning)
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
            val problem = request.problem
            require(objective.fits(problem.sourceBoolCount, model.source.numIntVars, problem.sourceRealCount)) {
                "quadratic objective coordinate out of source range"
            }
            result = try {
                QuadraticStrategyAdapters(request, model, objective, sense, params, native, engine, cores,
                    publication, tuning, sourceArms).execute()
            } catch (_: CancellationException) {
                QuadraticOptimizationResult.Unknown(null, native.reason(), sense, SolveStats.EMPTY)
            }
        }
        QuadraticOptimizationExecution(
            request.publishSource(result, params, native.polynomial, acceptedSource, tuning),
            native.polynomialStats, native.numericalWork, native.work,
            if (result is QuadraticOptimizationResult.Unknown || result is QuadraticOptimizationResult.BestFound) {
                native.declinedResource
            } else native.resource,
        ).also { it.retainPublication(acceptedSource?.source) }
    }.withSourceSemantics(request.preparedPlan.sourceSemantics)
}
