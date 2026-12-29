package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import kotlin.coroutines.cancellation.CancellationException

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
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    boundCancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    session: SmtLiveSession? = null,
): DeferredSourceOutcome {
    if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    return try {
        val captured = captureSmtSource(commands, cancellation)
        cancellation.polynomialSourceCheckpoint(1)
        val polymorphic = reduceSmtPolymorphism(captured, cancellation)
        cancellation.polynomialSourceCheckpoint(1)
        val needsExposure = needsSmtGroundExposure(polymorphic, cancellation)
        // The instances of a polymorphic symbol are tied to it by the recipes of the ground reductions.
        val isDirect = polymorphic.polymorphicModel == null
        val direct = if (isDirect) exportSmtBitVectors(polymorphic, settings, cancellation, semantics) else null
        val lowered = direct ?: run {
            if (captured.original?.hasConstantArray == true) {
                smtUnsupported("constant arrays need a script without real functions, products of reals, sort " +
                    "parameters, sorts with arguments and datatypes that hold themselves at other arguments")
            }
            val datatypes = exposeSmtGroundDatatypes(polymorphic, cancellation)
            cancellation.polynomialSourceCheckpoint(1)
            val exposed = if (needsExposure || datatypes.datatypes != null) {
                exposeSmtGroundFunctions(datatypes, cancellation)
            } else {
                datatypes
            }
            cancellation.polynomialSourceCheckpoint(1)
            val arrays = reduceSmtGroundArrays(exposed, cancellation)
            cancellation.polynomialSourceCheckpoint(1)
            val finishedDatatypes = finishSmtGroundDatatypes(arrays, cancellation)
            cancellation.polynomialSourceCheckpoint(1)
            val ground = reduceSmtGroundFunctions(finishedDatatypes, cancellation)
            cancellation.polynomialSourceCheckpoint(1)
            val isDeclined = isDirect && ground === polymorphic
            val exported = if (isDeclined) null else exportSmtBitVectors(ground, settings, cancellation, semantics)
            exported ?: lowerSmtReduction(
                eliminateSmtWords(ground, cancellation), unboundedIntLo, unboundedIntHi, settings, cancellation,
                semantics, boundCancellation,
            )
        }
        val problem = lowered.withSessionArm(commands, session)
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

internal fun lowerSmtReduction(
    reduction: SmtReduction,
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    boundCancellation: ExecutionControl = cancellation,
    arithmeticReduced: Boolean = false,
): SmtLibProblem {
    cancellation.polynomialSourceCheckpoint(1)
    val capture = SmtScalarCapture(reduction, cancellation)
    val result = try {
        if (reduction.original?.hasRealFunction == true) {
            smtUnsupported("real functions require their original source domains")
        }
        captureFactors(capture.commands, unboundedIntLo, unboundedIntHi, settings, cancellation, boundCancellation,
            semantics, capture.semanticDeclarations)
    } catch (factorFailure: UnsupportedSmtException) {
        if (cancellation()) throw PolynomialSourceInterrupted()
        try {
            captureSmtFormula(capture.commands, cancellation, semantics, capture.semanticDeclarations)
                .sourceProblem(semantics, settings)
        } catch (_: UnsupportedSmtException) {
            if (arithmeticReduced) throw factorFailure
            cancellation.polynomialSourceCheckpoint(1)
            val arithmetic = reduceSmtArithmetic(reduction, cancellation)
            return lowerSmtReduction(arithmetic, unboundedIntLo, unboundedIntHi, settings,
                cancellation, semantics, boundCancellation, arithmeticReduced = true)
        }
    }
    return capture.bind(result)
}

private fun SmtLibPolynomialProblem.sourceProblem(
    semantics: EffectiveSourceSemantics,
    settings: ProblemSettings,
): SmtLibProblem {
    transcendental?.let { functions ->
        return SmtLibProblem(SourceAttachment(functions, settings), null, functions.intVarNames,
            functions.boolVarNames, functions.realVarNames, functions.objectiveSense)
    }
    if (intVarNames.isNotEmpty()) {
        val source = integerSource(semantics)
        return SmtLibProblem(SourceAttachment(source, settings), null, source.intVarNames,
            source.boolVarNames, source.realVarNames, objectiveSense, objective)
    }
    val source = realSource(semantics)
    return SmtLibProblem(SourceAttachment(source, settings), null,
        emptyMap(), source.boolVarNames, source.realVarNames, objectiveSense, objective)
}

private fun captureFactors(
    commands: List<SmtScalarCommand>,
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    boundCancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    semanticDeclarations: Set<String>,
): SmtLibProblem {
    val builder = Compiler.Builder(unboundedIntLo, unboundedIntHi, settings = settings,
        sourceCancellation = cancellation, boundCancellation = boundCancellation,
        semantics = semantics, semanticDeclarations = semanticDeclarations)
    for (command in commands) {
        cancellation.polynomialSourceCheckpoint(1)
        builder.accept(command)
    }
    cancellation.polynomialSourceCheckpoint(1)
    if (builder.objectiveSpec == null) return builder.build()
    val objective = try {
        captureSmtFormula(commands, cancellation, semantics, semanticDeclarations, objectiveOnly = true).also {
            if (it.transcendental != null) smtUnsupported("function objective requires its source expression")
            if (it.objective == null) smtUnsupported("objective requires an exact source expression")
        }
    } catch (unsupported: UnsupportedSmtException) {
        val source = builder.build()
        if (!source.hasDeclaredAffineObjective()) throw unsupported
        return source
    }
    return objective.bindObjective(builder.buildSource(), cancellation)
}
