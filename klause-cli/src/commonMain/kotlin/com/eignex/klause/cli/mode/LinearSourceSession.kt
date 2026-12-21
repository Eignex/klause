package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.interruptedSolvable
import com.eignex.klause.cli.driver.linearSourceSolvable
import com.eignex.klause.cli.output.BufferedArithmeticOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.arithmeticObjectiveText
import com.eignex.klause.cli.output.linearFeasibilityRowScale
import com.eignex.klause.cli.output.linearNumericalSemantics
import com.eignex.klause.cli.output.linearOptimalityTolerance
import com.eignex.klause.cli.output.parseKeyValueWitness
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.LinearSourceConclusion
import com.eignex.klause.solver.pipeline.LinearSourceOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.floor
import kotlin.time.TimeMark

internal abstract class LinearSourceSession(private val format: SourceFormat) : ModeSession {
    private var state = LinearSourceOutputState()

    protected fun resetOutput() {
        state = LinearSourceOutputState()
    }

    protected fun describeObjective(sense: ObjectiveSense?, context: RunContext) {
        if (context.options.outputFormat == OutputFormat.AUTO) {
            println("c sourceObjectiveSense=${sense?.name ?: "SATISFY"}")
        }
    }

    protected fun solveSource(
        source: LinearSourceProblem,
        rowNames: List<String>,
        context: RunContext,
        elapsedMs: Long,
    ): Solvable = solveCapturedSource(SourceAttachment(source, context.config.problemSettings()),
        rowNames, context, elapsedMs)

    protected fun <T : Any> solveExactMip(
        context: RunContext,
        start: TimeMark,
        solve: (T, RunContext, Long) -> Solvable,
        capture: (ExecutionControl) -> T?,
    ): Solvable {
        val source = context.routingPreparationCancellation().use { scope -> capture(scope.control) }
        val elapsed = start.elapsedNow().inWholeMilliseconds
        if (source == null) return interruptedSolvable(TerminationReason.Timeout, elapsed)
        return solve(source, context, elapsed)
    }

    protected fun solveNumericalQuadraticSource(
        semantics: EffectiveSourceSemantics,
        rowNames: List<String>,
        context: RunContext,
        start: TimeMark,
        capture: (ExecutionControl) -> QuadraticSourceProblem?,
    ): Solvable = context.routingPreparationCancellation().use { scope ->
        val source = capture(scope.control)
        val elapsedMs = start.elapsedNow().inWholeMilliseconds
        if (source == null) {
            describeSource(semantics, rowNames, context, analytic = true)
            return@use interruptedSolvable(
                if (scope.control()) TerminationReason.Timeout else TerminationReason.Unsupported, elapsedMs,
            )
        }
        solveCapturedSource(SourceAttachment(source, context.config.problemSettings()), rowNames, context, elapsedMs)
    }

    private fun solveCapturedSource(
        source: SourceAttachment,
        rowNames: List<String>,
        context: RunContext,
        elapsedMs: Long,
    ): Solvable {
        describeSource(source.semantics, rowNames, context)
        val output = state
        return linearSourceSolvable(
            source,
            context,
            { witness ->
                output.witness = witness
                renderLinearSourceWitness(witness)
            },
            elapsedMs,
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
        )
    }

    final override fun output(context: RunContext): OutputProtocol {
        val output = state
        return LinearSourceOutput(
            sourceWitness = { output.witness },
            effectiveDeclarations = output.effectiveDeclarations,
            rowNames = output.rowNames,
            analytic = output.analytic,
            exactEnvelope = context.options.sourceOptions.linearToleranceEnvelope,
            format = format,
        )
    }

    final override fun parseWitness(rendered: String): ParsedWitness = parseKeyValueWitness(rendered)
}

private class LinearSourceOutputState(
    val effectiveDeclarations: Boolean = false,
    val rowNames: List<String> = emptyList(),
    val analytic: Boolean = false,
) {
    var witness: LinearSourceWitness? = null
}

internal fun renderLinearSourceWitness(witness: LinearSourceWitness): String {
    val variables = witness.source.variables
    val values = witness.values
    return buildString {
        append("v")
        for (index in variables.indices) append(" ${variables[index].name}=${exactLinearNumber(values[index])}")
    }
}

internal class LinearSourceOutput(
    private val sourceWitness: () -> LinearSourceWitness? = { null },
    private val effectiveDeclarations: Boolean = false,
    private val rowNames: List<String> = emptyList(),
    private val exactEnvelope: Boolean = false,
    private val format: SourceFormat = SourceFormat.MPS,
    private val analytic: Boolean = false,
) : BufferedArithmeticOutput() {
    private fun exactSourceWitness(): Boolean? = sourceWitness()?.exact

    private fun witnessQualification(witness: LinearSourceWitness): String = when {
        !witness.exact -> "$format source tolerance witness"
        !exactEnvelope && witness.source.semantics.effective.feasibilityTolerance?.isExact == false ->
            "numerical $sourceScope $format source witness with zero violation"
        else -> "exact $sourceScope $format source witness"
    }

    private var bestObjective: Long? = null
    private var linearSource: LinearSourceOutcome? = null
    private var nativeOptimumExact = false
    private var quadratic: QuadraticOptimizationResult? = null

    override fun onLinearSourceResult(result: SourceExecutionResult) {
        val qualified = result.linearSource ?: return
        linearSource = qualified
        // Under a positive tolerance a native optimum rests on numerical LP deductions.
        val certified = qualified.source.semantics.effective.feasibilityTolerance?.isExact != false
        nativeOptimumExact = if (result is SourceExecutionResult.Finite) {
            certified && (result.result.outcome as? FiniteSolveOutcome.Completed)?.bestSample?.let {
                it.numRealVars == 0 || it.exactReals != null
            } == true
        } else qualified.nativeConclusion == LinearSourceConclusion.OPTIMAL
    }

    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        quadratic = result
    }

    override fun onSolutionObjective(objective: Long?) {
        if (objective != null) bestObjective = objective
    }

    override val commentPrefix: String = "c"
    override val streamObjective: Boolean = true

    override fun formatObjective(objective: Long): String = objective.toString()

    override fun formatContinuousObjective(objective: Double): String = wholeOrDecimal(objective)

    override fun formatExactObjective(objective: BigFraction): String = exactLinearNumber(objective)

    // A tolerance witness states its largest source-unit violation; one beyond the absolute tolerance, which a row
    // admits on its equilibrated scale or the relative component admits, also prints a warning naming which can. The
    // witness lists the nonzero exponents of its rows that miss by more than the absolute tolerance, and none when no
    // such row has one, so a reader checks every other row against the absolute tolerance as written.
    override fun arithmeticWitnessPreamble(): List<String> {
        val witness = sourceWitness() ?: return emptyList()
        if (witness.exact) return listOf("c ${witnessQualification(witness)}")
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

    // A satisfaction run prints its point only at completion, with the same lines a streamed witness carries.
    override fun completionWitnessPreamble(): List<String> = arithmeticWitnessPreamble()

    override fun formatArithmeticObjective(objective: SourceValue): String = when (objective) {
        is SourceValue.Rational -> exactLinearNumber(objective.value)
        is SourceValue.Algebraic -> objective.value.rational?.let(::exactLinearNumber)
            ?: arithmeticObjectiveText(objective)
        is SourceValue.Extension -> arithmeticObjectiveText(objective)
    }

    override fun statusLine(verdict: Verdict): String = if (linearSource != null) {
        when (verdict) {
            Verdict.OPTIMAL -> if (best == null) "s UNKNOWN" else "s OPTIMUM FOUND"
            Verdict.SATISFIABLE, Verdict.BEST_FOUND -> if (best == null) "s UNKNOWN" else "s SATISFIABLE"
            Verdict.UNBOUNDED -> if (best == null) "s UNKNOWN" else "s UNBOUNDED"
            Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
            Verdict.UNKNOWN -> "s UNKNOWN"
        }
    } else when (verdict) {
        Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.OPTIMAL ->
            when {
                best == null -> "s UNKNOWN"
                verdict == Verdict.OPTIMAL -> "s OPTIMUM FOUND"
                else -> "s SATISFIABLE"
            }

        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"

        Verdict.UNBOUNDED -> if ((analytic || quadratic is QuadraticOptimizationResult.Unbounded) && best != null) {
            "s UNBOUNDED"
        } else "s UNKNOWN"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    override fun lpStatisticPairs(stats: SolveStats): List<Pair<String, String>> {
        val pairs = super.lpStatisticPairs(stats)
        val qualified = linearSource
        val key = if (qualified != null) when {
            !qualified.nativeClaimsUnrestricted -> "restrictedModelLpRootBound"
            qualified.nominalSourceExact && qualified.claimsCoverTolerance -> "lpRootBound"
            qualified.nominalSourceExact -> "nominalSourceLpRootBound"
            else -> "workingModelLpRootBound"
        } else "lpRootBound"
        val scoped = pairs.map { (name, value) -> (if (name == "lpRootBound") key else name) to value }
        return if (pairs.any { it.first == "lpRootBound" }) {
            scoped + ("${key}Scale" to (qualified?.objectiveScale?.toString() ?: "1"))
        } else pairs
    }

    override fun keepStat(key: String): Boolean = true

    override fun completionMetadata(verdict: Verdict): List<String> {
        val result = quadratic
        if (result is QuadraticOptimizationResult.UnattainedLimit) {
            val minimize = result.sense == ObjectiveSense.MINIMIZE
            val status = if (minimize) "unattained-infimum" else "unattained-supremum"
            val direction = if (minimize) "lower" else "upper"
            return listOf("optimizationStatus=$status", "objectiveBoundDirection=$direction",
                "objectiveBound=${formatArithmeticObjective(SourceValue.Algebraic(result.bound.value))}",
                "objectiveBoundStrict=${result.bound.strict}")
        }
        if (result is QuadraticOptimizationResult.Optimal && !result.gapClosed && best != null) {
            return listOf("optimizationStatus=attained-optimum")
        }
        linearSource?.let { source ->
            if (best == null) return emptyList()
            if (verdict == Verdict.OPTIMAL && source.conclusion == LinearSourceConclusion.OPTIMAL) {
                // The incumbent lies within the optimality gap of a proved bound that need not be attained.
                source.gapBound?.let { bound ->
                    val direction = if (source.source.objective?.sense == ObjectiveSense.MAXIMIZE) "upper" else "lower"
                    return listOf("optimizationStatus=gap-optimum", "objectiveBoundDirection=$direction",
                        "objectiveBound=${exactLinearNumber(bound)}", "objectiveBoundStrict=false")
                }
                val attained = source.incumbent?.objective?.let { it == source.acceptedObjectiveBound } == true ||
                    (source.nominalSourceExact && source.claimsCoverTolerance && source.incumbent?.exact == true &&
                        nativeOptimumExact)
                val status = if (source.numericalClaims && !attained) "tolerance-optimum" else "attained-optimum"
                return listOf("optimizationStatus=$status")
            }
            if (source.nativeConclusion != LinearSourceConclusion.OPTIMAL) return emptyList()
            val status = when {
                source.nativeGapBound != null -> "gap-optimum"
                source.nominalSourceExact && source.incumbent?.exact == true && nativeOptimumExact -> "attained-optimum"
                else -> "tolerance-optimum"
            }
            return listOf("${source.nativeScope()}OptimizationStatus=$status")
        }
        if (verdict != Verdict.OPTIMAL || best == null) return emptyList()
        val status = when (exactSourceWitness()) {
            true -> "attained-optimum"
            false -> "tolerance-optimum"
            null -> return emptyList()
        }
        return listOf("optimizationStatus=$status")
    }

    override fun verdictReason(verdict: Verdict): String? {
        val cause = super.verdictReason(verdict)
        linearSource?.let { return linearSourceReason(it, cause) }
        val witness = sourceWitness()?.let(::witnessQualification)
        val declarationQualification = if (effectiveDeclarations) {
            "$format source scope=effective declaration defaults"
        } else null
        return listOfNotNull(declarationQualification, witness, cause)
            .joinToString("; ").ifEmpty { null }
    }

    private fun linearSourceReason(source: LinearSourceOutcome, cause: String?): String? {
        val declaration = if (effectiveDeclarations) "$format source scope=effective declaration defaults" else null
        val witness = source.incumbent?.let(::witnessQualification)
        val scope = when {
            !source.nativeClaimsUnrestricted -> "restricted-model"
            source.nominalSourceExact -> "nominal"
            else -> "working-model"
        }
        val qualification = when {
            !source.nativeClaimsUnrestricted && source.nativeConclusion in setOf(
                LinearSourceConclusion.OPTIMAL, LinearSourceConclusion.UNSATISFIABLE,
            ) -> "$scope terminal does not cover the unrestricted source"
            source.numericalClaims && source.nativeConclusion == LinearSourceConclusion.OPTIMAL &&
                source.conclusion != LinearSourceConclusion.OPTIMAL ->
                "$scope optimum lacks a checked consistent terminal source point"
            source.numericalClaims && source.nativeConclusion == LinearSourceConclusion.UNSATISFIABLE &&
                source.conclusion != LinearSourceConclusion.UNSATISFIABLE ->
                "$scope refutation conflicts with an accepted source witness"
            source.nativeConclusion == LinearSourceConclusion.UNSATISFIABLE &&
                source.conclusion != LinearSourceConclusion.UNSATISFIABLE ->
                "$scope refutation; tolerance-accepted feasibility unproved"
            source.nativeConclusion == LinearSourceConclusion.OPTIMAL &&
                source.conclusion != LinearSourceConclusion.OPTIMAL ->
                "$scope optimization result; tolerance-accepted optimality unproved"
            source.nativeConclusion == LinearSourceConclusion.UNBOUNDED &&
                source.conclusion != LinearSourceConclusion.UNBOUNDED ->
                "$scope unboundedness; source recession proof unproved"
            else -> null
        }
        val numerical = if (source.numericalClaims && source.conclusion in setOf(
                LinearSourceConclusion.OPTIMAL, LinearSourceConclusion.UNSATISFIABLE, LinearSourceConclusion.UNBOUNDED,
            )) "$format numerical status under configured tolerances" else null
        return listOfNotNull(declaration, numerical, qualification, witness, cause)
            .joinToString("; ").ifEmpty { null }
    }

    private val sourceScope: String get() = if (effectiveDeclarations) "effective" else "original"
}

private fun LinearSourceOutcome.nativeScope(): String = when {
    !nativeClaimsUnrestricted -> "restrictedModel"
    nominalSourceExact -> "nominalSource"
    else -> "workingModel"
}

// Terminating rationals within 64 decimal places print as decimals, others as fractions.
private fun exactLinearNumber(value: BigFraction): String {
    val negative = value.signum() < 0
    val magnitude = if (negative) -value.num else value.num
    val whole = magnitude / value.den
    var remainder = magnitude % value.den
    if (remainder == BIG_ZERO) return "${if (negative) "-" else ""}$whole"
    val fractional = StringBuilder()
    repeat(64) {
        remainder *= bigIntOf(10L)
        fractional.append(remainder / value.den)
        remainder %= value.den
        if (remainder == BIG_ZERO) {
            return "${if (negative) "-" else ""}$whole.$fractional"
        }
    }
    return value.toString()
}

// A whole value prints as one, so reals that resolve integrally read the same as a discrete objective.
private fun wholeOrDecimal(value: Double): String =
    if (value == floor(value) && abs(value) < MAX_EXACT_WHOLE) value.toLong().toString() else value.toString()

// 2^53: past it the whole-number shortcut would print a rounded neighbour as though it were exact.
private const val MAX_EXACT_WHOLE = 9.007199254740992E15
