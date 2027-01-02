package com.eignex.klause.cli.mode
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.cli.driver.SolverOutputProtocol
import com.eignex.klause.cli.driver.preparedSourceSolvable
import com.eignex.klause.cli.driver.routeLinearSource
import com.eignex.klause.cli.openInputBinary
import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.decimalObjectiveText
import com.eignex.klause.cli.output.formatNumber
import com.eignex.klause.cli.output.linearFeasibilityRowScale
import com.eignex.klause.cli.output.linearNumericalSemantics
import com.eignex.klause.cli.output.linearOptimalityTolerance
import com.eignex.klause.cli.output.objectiveBoundFields
import com.eignex.klause.cli.output.parseKeyValueWitness
import com.eignex.klause.cli.output.unattainedStatus
import com.eignex.klause.cli.output.wholeOrDecimal
import com.eignex.klause.cli.stats.LpBoundStat
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipPreparedMetadata
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsLoweringException
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.amplNlSemantics
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.source.DeferredSource
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.stats.LpStats
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.isZero

internal abstract class LinearSourceSession(private val format: SourceFormat) : SolverModeSession {
    private var state = LinearSourceOutputState()

    internal fun describeObjective(sense: ObjectiveSense?, context: RunContext) {
        if (context.options.outputFormat == OutputFormat.AUTO) {
            println("c sourceObjectiveSense=${sense?.name ?: "SATISFY"}")
        }
    }

    internal fun solveDeferredMip(
        model: DeferredSource,
        context: RunContext,
        analyticOnDecline: Boolean = false,
    ): Solvable {
        val attachment = SourceAttachment(model, context.config.problemSettings())
        val (invocation, lpStats) = context.routeLinearSource(attachment)
        val metadata = invocation.deferredMetadata as? MipPreparedMetadata
        describeSource(
            model.semantics,
            metadata?.rowNames.orEmpty(),
            context,
            analytic = metadata?.analytic ?: analyticOnDecline,
        )
        warnDroppedCoefficients(model.semantics, metadata, context.diagnostic)
        return deferredMipSolvable(invocation, metadata, lpStats)
    }

    private fun deferredMipSolvable(
        invocation: PreparedSourceInvocation,
        metadata: MipPreparedMetadata?,
        lpStats: LpStats,
    ): Solvable {
        val original = invocation.source.originalSource
        if (original is LinearSourceProblem || original is QuadraticSourceProblem) {
            val output = state
            return Solvable.LinearSource(invocation, lpStats) { witness ->
                output.witness = witness
                renderLinearSourceWitness(witness, output.numerical)
            }
        }
        val functionColumns = metadata?.functionColumnNames
        val namedMaps = when (original) {
            is TranscendentalProblem -> original.intVarNames to original.realVarNames
            is NonlinearIntegerProblem -> original.intVarNames to original.realVarNames
            is PolynomialRealProblem -> emptyMap<String, Int>() to original.realVarNames
            else -> null
        }
        fun solvable(render: (Sample) -> String, renderOpen: (OpenTheoryAssignment) -> String) =
            preparedSourceSolvable(invocation, render, renderOpen, lpStats)
        if (namedMaps != null && functionColumns != null) {
            return solvable(
                render = { error("source requires its exact coordinate renderer") },
                renderOpen = exactNamedRenderer(namedMaps.first, namedMaps.second, functionColumns),
            )
        }
        val exactColumns = metadata?.exactColumns
        if (exactColumns != null) {
            val render = exactColumnRenderer(exactColumns)
            return solvable({ render(OpenTheoryAssignment.Sampled(it)) }, render)
        }
        return solvable(
            render = { error("declined deferred MIP source has no coordinate renderer") },
            renderOpen = { error("declined deferred MIP source has no coordinate renderer") },
        )
    }

    protected fun describeSource(
        semantics: EffectiveSourceSemantics,
        rowNames: List<String>,
        context: RunContext,
        analytic: Boolean = false,
    ) {
        context.sourceSemantics = semantics
        if (context.options.outputFormat == OutputFormat.AUTO) {
            println("c numericalSemantics=${linearNumericalSemantics(semantics)}")
            println("c optimalityTolerance=${linearOptimalityTolerance(semantics)}")
        }
        state = LinearSourceOutputState(
            semantics.declared.undeclaredIntegers != semantics.effective.undeclaredIntegers ||
                semantics.declared.undeclaredReals != semantics.effective.undeclaredReals,
            rowNames,
            analytic,
            context.numerical,
        )
    }

    final override fun output(context: RunContext): OutputProtocol {
        val output = state
        return LinearSourceOutput(
            sourceWitness = { output.witness },
            effectiveDeclarations = output.effectiveDeclarations,
            rowNames = output.rowNames,
            analytic = output.analytic,
            numerical = output.numerical,
            format = format,
            enumerate = context.options.enumerate,
        )
    }

    final override fun parseWitness(rendered: String): ParsedWitness = parseKeyValueWitness(rendered)
}

private fun warnDroppedCoefficients(
    semantics: EffectiveSourceSemantics,
    metadata: MipPreparedMetadata?,
    diagnostic: (String) -> Unit,
) {
    if (metadata == null || metadata.droppedCoefficients <= 0L) return
    val threshold = semantics.effective.magnitudes?.smallCoefficient ?: return
    diagnostic(
        "klause-cli: warning: dropped ${metadata.droppedCoefficients} MPS constraint coefficients of " +
            "magnitude at most ${threshold.numerator}/${threshold.denominator}; " +
            "--source-small-coefficient 0 keeps them and " +
            "--source-small-coefficient <N> sets a higher or lower threshold",
    )
}

private fun exactNamedRenderer(
    integers: Map<String, Int>,
    reals: Map<String, Int>,
    columnNames: List<String>,
): (OpenTheoryAssignment) -> String = { point ->
    buildString {
        append("v")
        for (name in columnNames) {
            val integer = integers[name]
            val value = if (integer != null) point.intValue(integer) else point.realValue(reals.getValue(name))
            append(" $name=$value")
        }
    }
}

private fun exactColumnRenderer(columns: Map<String, Int>): (OpenTheoryAssignment) -> String = { point ->
    buildString {
        append("v")
        for ((name, column) in columns) {
            val value = when {
                Term.isReal(column) -> point.realValue(Term.realVar(column))
                Term.isBool(column) -> {
                    val lit = Term.lit(column)
                    if (Lit.evaluate(lit, point.boolValue(Lit.variable(lit)))) "1" else "0"
                }
                else -> point.intValue(Term.intVar(column))
            }
            append(" $name=$value")
        }
    }
}

private class LinearSourceOutputState(
    val effectiveDeclarations: Boolean = false,
    val rowNames: List<String> = emptyList(),
    val analytic: Boolean = false,
    val numerical: Boolean = false,
) {
    var witness: LinearSourceWitness? = null
}

@InternalKlauseApi
fun renderLinearSourceWitness(witness: LinearSourceWitness, numerical: Boolean = false): String {
    val variables = witness.source.variables
    val values = witness.values
    return buildString {
        append("v")
        for (index in variables.indices) append(" ${variables[index].name}=${formatNumber(values[index], numerical)}")
    }
}

@InternalKlauseApi
class LinearSourceOutput(
    private val sourceWitness: () -> LinearSourceWitness? = { null },
    private val effectiveDeclarations: Boolean = false,
    private val rowNames: List<String> = emptyList(),
    private val numerical: Boolean = false,
    private val format: SourceFormat = SourceFormat.MPS,
    private val analytic: Boolean = false,
    enumerate: Boolean = false,
) : BufferedBestOutput(enumerate, supportsOptimization = true), SolverOutputProtocol {
    private fun witnessQualification(witness: LinearSourceWitness): String =
        if (numerical || !witness.exact) "$format source tolerance witness"
        else "exact $sourceScope $format source witness"

    private var linearSource: LinearSourceOutcome? = null
    private var quadratic: QuadraticOptimizationResult? = null

    override fun onLinearSourceResult(result: SourceExecutionResult) {
        linearSource = result.linearSource ?: return
    }

    override fun onQuadraticResult(result: QuadraticOptimizationResult) {
        quadratic = result
    }

    override fun formatContinuousObjective(objective: Double): String = wholeOrDecimal(objective)

    override fun formatExactObjective(objective: BigFraction): String = formatNumber(objective, numerical)

    // A tolerance witness states its largest source-unit violation; one beyond the absolute tolerance, which a row
    // admits on its equilibrated scale or the relative component admits, also prints a warning naming which can. The
    // witness lists the nonzero exponents of its rows that miss by more than the absolute tolerance, and none when no
    // such row has one, so a reader checks every other row against the absolute tolerance as written.
    override fun witnessPreamble(): List<String> {
        val witness = sourceWitness() ?: return emptyList()
        if (witness.exact && !numerical) return listOf("c ${witnessQualification(witness)}")
        val violation = witness.violation.toDouble()
        val lines = mutableListOf("c $format source tolerance witness", "c sourceViolation=$violation")
        val exponents = witness.scaledRowExponents
        if (exponents.values.any { it != 0 }) {
            lines += "c feasibilityRowScale=${linearFeasibilityRowScale(format, rowNames, exponents)}"
        }
        val policy = witness.source.semantics.effective.feasibilityTolerance ?: return lines
        val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
        if (witness.violation > absolute) {
            val tolerance = absolute.toDouble()
            val acceptance = if (policy.relative.numerator.isZero()) "a row accepts it on its equilibrated scale"
            else "the relative tolerance or a row's equilibrated scale accepts it"
            lines += "c warning: source violation $violation exceeds the absolute feasibility tolerance $tolerance " +
                "in source units; $acceptance"
        }
        return lines
    }

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
        incumbent(rendered, decimalObjectiveText(objective, numerical), stream = true)
        return true
    }

    override fun statusLine(verdict: Verdict): String {
        if (best == null && verdict.hasWitness) return "s UNKNOWN"
        if (verdict != Verdict.UNBOUNDED) return super.statusLine(verdict)
        val proved = linearSource != null || analytic || quadratic is QuadraticOptimizationResult.Unbounded
        return if (proved) "s UNBOUNDED" else "s UNKNOWN"
    }

    override fun lpBoundStat(): LpBoundStat {
        val source = linearSource
        val key = source?.byScope("restrictedModelLpRootBound", "lpRootBound", "workingModelLpRootBound")
            ?: "lpRootBound"
        return LpBoundStat(key, source?.objectiveScale?.toString() ?: "1")
    }

    override fun completionMetadata(verdict: Verdict): List<String> {
        val result = quadratic
        if (result is QuadraticOptimizationResult.UnattainedLimit) {
            return listOf("optimizationStatus=${result.sense.unattainedStatus}") + objectiveBoundFields(
                result.sense, decimalObjectiveText(SourceValue.Algebraic(result.bound.value), numerical),
                result.bound.strict,
            )
        }
        if (result is QuadraticOptimizationResult.Optimal && !result.gapClosed && best != null) {
            return listOf("optimizationStatus=attained-optimum")
        }
        linearSource?.let { source ->
            if (best == null) return emptyList()
            if (verdict == Verdict.OPTIMAL && source.conclusion == LinearSourceConclusion.OPTIMAL) {
                // The incumbent lies within the optimality gap of a proved bound that need not be attained.
                source.gapBound?.let { bound ->
                    val sense = source.source.objective?.sense ?: ObjectiveSense.MINIMIZE
                    return listOf("optimizationStatus=gap-optimum") +
                        objectiveBoundFields(sense, formatNumber(bound, numerical), strict = false)
                }
                return listOf("optimizationStatus=attained-optimum")
            }
            if (source.nativeConclusion != LinearSourceConclusion.OPTIMAL) return emptyList()
            val status = if (source.nativeGapBound != null) "gap-optimum" else "attained-optimum"
            val scope = source.byScope("restrictedModel", "nominalSource", "workingModel")
            return listOf("${scope}OptimizationStatus=$status")
        }
        if (verdict != Verdict.OPTIMAL || best == null || sourceWitness() == null) return emptyList()
        return listOf("optimizationStatus=attained-optimum")
    }

    override fun verdictReason(verdict: Verdict): String? {
        val cause = super.verdictReason(verdict)
        val declaration = if (effectiveDeclarations) "$format source scope=effective declaration defaults" else null
        val source = linearSource
        val witness = if (source == null) sourceWitness() else source.incumbent
        val numericalStatus = if (source?.numericalClaims == true && source.conclusion in setOf(
                LinearSourceConclusion.OPTIMAL, LinearSourceConclusion.UNSATISFIABLE, LinearSourceConclusion.UNBOUNDED,
            )) "$format numerical status under configured tolerances" else null
        return listOfNotNull(
            declaration, numericalStatus, source?.qualification(), witness?.let(::witnessQualification), cause,
        ).joinToString("; ").ifEmpty { null }
    }

    private fun LinearSourceOutcome.qualification(): String? {
        val scope = byScope("restricted-model", "nominal", "working-model")
        return when {
            !nativeClaimsUnrestricted && nativeConclusion in setOf(
                LinearSourceConclusion.OPTIMAL, LinearSourceConclusion.UNSATISFIABLE,
            ) -> "$scope terminal does not cover the unrestricted source"
            numericalClaims && nativeConclusion == LinearSourceConclusion.OPTIMAL &&
                conclusion != LinearSourceConclusion.OPTIMAL ->
                "$scope optimum lacks a checked consistent terminal source point"
            numericalClaims && nativeConclusion == LinearSourceConclusion.UNSATISFIABLE &&
                conclusion != LinearSourceConclusion.UNSATISFIABLE ->
                "$scope refutation conflicts with an accepted source witness"
            nativeConclusion == LinearSourceConclusion.UNSATISFIABLE &&
                conclusion != LinearSourceConclusion.UNSATISFIABLE ->
                "$scope refutation; source infeasibility unproved"
            nativeConclusion == LinearSourceConclusion.OPTIMAL &&
                conclusion != LinearSourceConclusion.OPTIMAL ->
                "$scope optimization result; source optimality unproved"
            nativeConclusion == LinearSourceConclusion.UNBOUNDED &&
                conclusion != LinearSourceConclusion.UNBOUNDED ->
                "$scope unboundedness; source recession proof unproved"
            else -> null
        }
    }

    private val sourceScope: String get() = if (effectiveDeclarations) "effective" else "original"
}

private fun LinearSourceOutcome.byScope(restricted: String, nominal: String, working: String): String = when {
    !nativeClaimsUnrestricted -> restricted
    nominalSourceExact -> nominal
    else -> working
}

@InternalKlauseApi
interface LinearCliMode : CliMode {
    override fun newSession(): SolverModeSession
}

private fun linearMode(
    names: List<String>,
    extensions: List<String>,
    format: SourceFormat,
    loadFn: LinearSourceSession.(String, RunContext) -> Solvable,
): LinearCliMode = object : LinearCliMode {
    override val names = names
    override val extensions = extensions
    override fun newSession(): SolverModeSession = object : LinearSourceSession(format) {
        override fun load(path: String, context: RunContext): Solvable = loadFn(path, context)
    }
}

@InternalKlauseApi
val MpsMode: LinearCliMode = linearMode(listOf("mps"), listOf("mps", "qps"), SourceFormat.MPS) { path, context ->
    try {
        val parsed = context.readSource(path, mpsSemantics) { s, o -> Mps.parse(s, o) }
        solveDeferredMip(parsed, context, analyticOnDecline = parsed.hasFunctionConstraints)
    } catch (e: MpsLoweringException) {
        throw FormatException("MPS", e.message.orEmpty().removePrefix("MPS: "), e)
    }
}

@InternalKlauseApi
val LpMode: LinearCliMode = linearMode(listOf("lp"), listOf("lp"), SourceFormat.LP) { path, context ->
    val model = context.readSource(path, lpSemantics) { s, o -> Lp.parse(s, o) }
    describeObjective(model.embeddedObjectiveSense, context)
    solveDeferredMip(model, context, analyticOnDecline = model.hasFunctionConstraints)
}

@InternalKlauseApi
val AmplNlMode: LinearCliMode = linearMode(listOf("nl", "ampl-nl"), listOf("nl"), SourceFormat.AMPL_NL) { path, ctx ->
    val model = openInputBinary(path).use { AmplNl.parse(it, ctx.sourceOverrides(amplNlSemantics)) }
    ctx.clock.sourceRead()
    describeObjective(model.embeddedObjectiveSense, ctx)
    solveDeferredMip(model, ctx, analyticOnDecline = true)
}
