package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.RecordedClauseLimitExceeded
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import kotlin.coroutines.cancellation.CancellationException

internal fun smtUnsupported(msg: String): Nothing = throw UnsupportedSmtException(msg)

internal fun readSmtCommands(source: CharSource): List<SExpr> = try {
    SExprReader(source).readAll()
} finally {
    source.close()
}

internal fun embeddedSmtObjectiveSense(commands: List<SExpr>): ObjectiveSense? {
    for (expression in commands) {
        val list = expression as? SExpr.SList ?: continue
        val head = list.headText ?: continue
        when (head) {
            "exit" -> return null
            "minimize" -> return ObjectiveSense.MINIMIZE
            "maximize" -> return ObjectiveSense.MAXIMIZE
        }
    }
    return null
}

internal fun prepareSmtDocument(
    commands: List<SExpr>,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    boundCancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    incrementalCheck: SmtIncrementalCheck? = null,
): DeferredSourceOutcome {
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    if (incrementalCheck != null && !semantics.hasOverrides) {
        val problem = incrementalSmtSessionProblem(incrementalCheck, settings, semantics)
        return DeferredSourceOutcome.Ready(
            attachment = problem.source,
            sense = problem.source.embeddedObjectiveSense?.let { problem.sense },
            metadata = problem,
        )
    }
    return try {
        val captured = captureSmtSource(commands, cancellation)
        cancellation.polynomialSourceCheckpoint(1)
        val polymorphic = reduceSmtPolymorphism(captured, cancellation)
        cancellation.polynomialSourceCheckpoint(1)
        if (holdsSmtTheories(polymorphic.commands, cancellation)) {
            if (semantics.relaxesFeasibility) {
                smtUnsupported("a tolerance on reals beside functions, arrays or datatypes")
            }
            val deferred = deferredSmtSessionProblem(polymorphic, settings, semantics, cancellation)
            return DeferredSourceOutcome.Ready(
                attachment = deferred.source,
                sense = deferred.source.embeddedObjectiveSense?.let { deferred.sense },
                metadata = deferred,
            )
        }
        val lowered = try {
            exportSmtProblem(polymorphic, settings, cancellation, semantics, boundCancellation)
        } catch (exceeded: RecordedClauseLimitExceeded) {
            if (semantics.relaxesFeasibility) {
                return DeferredSourceOutcome.Declined(TerminationReason.RepresentationDeclined, exceeded.message)
            }
            val deferred = deferredSmtSessionProblem(polymorphic, settings, semantics, cancellation)
            return DeferredSourceOutcome.Ready(
                attachment = deferred.source,
                sense = deferred.source.embeddedObjectiveSense?.let { deferred.sense },
                metadata = deferred,
            )
        }
        val problem = lowered.withSessionArm(commands)
        val linearObjective = problem.objective?.toLinearObjective()
        val hasObjective = linearObjective != null || problem.quadraticObjective != null
        DeferredSourceOutcome.Ready(
            attachment = problem.source,
            objective = linearObjective,
            quadraticObjective = problem.quadraticObjective,
            sense = if (hasObjective) problem.sense else null,
            metadata = problem,
        )
    } catch (_: PolynomialSourceInterrupted) {
        DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    } catch (_: CancellationException) {
        DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    } catch (declined: PolynomialSourceRepresentationDeclined) {
        DeferredSourceOutcome.Declined(TerminationReason.RepresentationDeclined, declined.message)
    }
}
