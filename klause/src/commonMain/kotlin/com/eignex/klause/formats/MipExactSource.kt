package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.util.ExecutionControl

// An LP or MPS source captured at zero feasibility tolerance, lowered to exact factors when it is prepared.
internal class MipExactSource(
    private val affine: LinearSourceProblem,
    private val quadratic: QuadraticSourceProblem?,
    private val rowNames: List<String>,
    private val settings: ProblemSettings,
    private val stop: ExecutionControl,
    private val droppedCoefficients: Long = 0L,
) {
    fun prepareQuadratics(sense: ObjectiveSense?): DeferredSourceOutcome {
        val source = requireNotNull(quadratic)
        val view = lowerQuadraticSource(source, source.linearized, settings, stop) ?: return cancelled()
        val columns = columnsByName(view)?.takeUnless { stop() } ?: return cancelled()
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(view.model),
            quadraticObjective = view.objective?.toQuadraticObjectiveSpec(),
            sense = sense,
            metadata = MipPreparedMetadata(
                rowNames, exactColumns = columns, droppedCoefficients = droppedCoefficients,
            ),
        )
    }

    fun prepareFunctions(
        functions: List<MipFunctionalConstraint>,
        expressions: MipExpressionSections?,
        sense: ObjectiveSense,
    ): DeferredSourceOutcome {
        val view = if (quadratic != null) {
            lowerQuadraticSource(quadratic, quadratic.linearized, settings, stop, allowBooleanIndicators = false)
        } else {
            lowerLinearSource(
                affine, settings, numerical = false, stop,
                allowIntegralRealBounds = false, allowBooleanIndicators = false,
            )
        } ?: return cancelled()
        val columns = columnsByName(view) ?: return cancelled()
        val source = mipFunctionSource(
            view.model, columns, affine, functions, view.objective, view.objectiveScale, sense, stop, expressions,
        )?.takeUnless { stop() } ?: return cancelled()
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(source.problem, settings),
            metadata = MipPreparedMetadata(
                rowNames, functionColumnNames = source.columnNames, droppedCoefficients = droppedCoefficients,
                analytic = true,
            ),
        )
    }

    private fun columnsByName(view: LinearSourceView): Map<String, Int>? =
        affine.variableValues.mapMipColumns(view.columns, stop) { name, term -> name to term }?.toMap()

    private fun cancelled() = DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
}
