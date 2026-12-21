package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import kotlin.coroutines.cancellation.CancellationException

internal fun parseSmtLibSource(
    openSource: () -> CharSource,
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semanticOverrides: SemanticOverrides,
): SmtLibProblem? {
    val semantics = resolveSmtLibSemantics(unboundedIntLo, unboundedIntHi, semanticOverrides)
    if (cancellation()) return null
    return try {
        val commands = withSource(openSource) { source ->
            val reader = SExprReader(AdmissionSource(source, cancellation))
            val commands = ArrayList<SExpr>()
            while (true) {
                cancellation.polynomialSourceCheckpoint(1)
                commands.add(reader.readCommandOrNull() ?: break)
            }
            commands
        }
        admitSmtCommands(commands, unboundedIntLo, unboundedIntHi, settings, cancellation, semantics)
    } catch (_: PolynomialSourceInterrupted) {
        null
    }
}

internal fun admitSmtCommands(
    commands: List<SExpr>,
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
): SmtLibProblem {
    val polymorphic = reduceSmtPolymorphism(captureSmtSource(commands, cancellation), cancellation)
    val exposed = if (needsSmtGroundExposure(polymorphic, cancellation)) {
        exposeSmtGroundFunctions(polymorphic, cancellation)
    } else polymorphic
    val arrays = reduceSmtGroundArrays(exposed, cancellation)
    val ground = reduceSmtGroundFunctions(arrays, cancellation)
    val reduction = lowerSmtBitVectors(ground, cancellation)
    return lowerSmtReduction(reduction, unboundedIntLo, unboundedIntHi, settings, cancellation, semantics)
}

internal fun lowerSmtReduction(
    reduction: SmtReduction,
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    arithmeticReduced: Boolean = false,
): SmtLibProblem {
    val capture = SmtScalarCapture(reduction, cancellation)
    val result = try {
        if (reduction.original?.terms?.any { it.operator in setOf("exp", "log", "sin", "cos", "pi") } == true) {
            smtUnsupported("real functions require their original source domains")
        }
        captureFactors(capture.commands, unboundedIntLo, unboundedIntHi, settings, cancellation, semantics,
            capture.semanticDeclarations)
    } catch (factorFailure: UnsupportedSmtException) {
        if (cancellation()) throw PolynomialSourceInterrupted()
        try {
            captureSmtFormula(capture.commands, cancellation, semantics, capture.semanticDeclarations)
                .sourceProblem(semantics, settings)
        } catch (_: UnsupportedSmtException) {
            if (arithmeticReduced) throw factorFailure
            val arithmetic = reduceSmtArithmetic(reduction, cancellation)
            return lowerSmtReduction(arithmetic, unboundedIntLo, unboundedIntHi, settings,
                cancellation, semantics, arithmeticReduced = true)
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

private class AdmissionSource(private val source: CharSource, private val cancellation: ExecutionControl) : CharSource {
    private var closed = false

    override fun close() {
        if (closed) return
        closed = true
        source.close()
    }

    override fun next(): String? {
        if (closed) return null
        if (cancellation()) throw PolynomialSourceInterrupted()
        return source.next()
    }
}

private fun captureFactors(
    commands: List<SmtScalarCommand>,
    unboundedIntLo: Long,
    unboundedIntHi: Long,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    semanticDeclarations: Set<String>,
): SmtLibProblem {
    val builder = Compiler.Builder(unboundedIntLo, unboundedIntHi, settings = settings,
        sourceCancellation = cancellation, semantics = semantics, semanticDeclarations = semanticDeclarations)
    for (command in commands) builder.accept(command)
    if (builder.objectiveSpec == null) return builder.build()
    var captureFailure: UnsupportedSmtException? = null
    val objective = try {
        captureSmtFormula(commands, cancellation, semantics, semanticDeclarations, objectiveOnly = true).also {
            if (it.transcendental != null) smtUnsupported("function objective requires its source expression")
            if (it.objective == null) smtUnsupported("objective requires an exact source expression")
        }
    } catch (unsupported: UnsupportedSmtException) {
        captureFailure = unsupported
        null
    }
    if (objective == null) {
        val source = builder.build()
        if (!source.hasDeclaredAffineObjective()) throw requireNotNull(captureFailure)
        return source
    }
    return objective.bindObjective(builder.buildSource(), cancellation)
}

private fun <T> withSource(
    openSource: () -> CharSource,
    read: (CharSource) -> T,
): T {
    val source = openSource()
    var interrupted = false
    val outcome = try {
        runCatching { read(source) }.also {
            if (it.exceptionOrNull() is PolynomialSourceInterrupted ||
                it.exceptionOrNull() is CancellationException
            ) interrupted = true
        }
    } finally {
        source.close()
    }
    if (interrupted) throw PolynomialSourceInterrupted()
    return outcome.getOrThrow()
}
