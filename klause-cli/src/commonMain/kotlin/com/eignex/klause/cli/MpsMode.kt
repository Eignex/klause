package com.eignex.klause.cli

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.LinearSourceConclusion
import com.eignex.klause.solver.pipeline.LinearSourceOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.openTextFile
import com.eignex.util.io.useSource
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.floor
import kotlin.time.TimeSource

// Captures numerical declarations, rows and objective once and registers them with the source invocation.
internal object MpsMode : CliMode {
    override val names = listOf("mps")
    override val extensions = listOf("mps")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        private var outputState = MpsOutputState()

        override fun flags(): List<FlagSpec> = emptyList()

        override fun load(path: String, common: CommonOptions): Solvable {
            val start = TimeSource.Monotonic.markNow()
            outputState = MpsOutputState()
            val overrides = common.sourceOverrides(mpsSemantics)
            val parsed = openTextFile(path).useSource { Mps.parse(it, overrides) }
            return common.routingPreparationCancellation().use { scope ->
                val stop = scope.control
                val source = parsed.toLinearSourceProblem(cancellation = stop) ?: return interruptedSolvable(
                    if (stop()) TerminationReason.Timeout else TerminationReason.Cancelled,
                    start.elapsedNow().inWholeMilliseconds,
                )
                common.sourceSemantics = source.semantics
                warnDroppedCoefficients(parsed, source, common.diagnostic)
                println("c numericalSemantics=${mpsNumericalSemantics(source.semantics)}")
                println("c optimalityTolerance=${mpsOptimalityTolerance(source.semantics)}")
                val state = MpsOutputState(
                    source.semantics.declared.undeclaredIntegers != source.semantics.effective.undeclaredIntegers ||
                        source.semantics.declared.undeclaredReals != source.semantics.effective.undeclaredReals,
                    parsed.constraints.map { it.name },
                )
                outputState = state
                val reconstruct = parsed.fitsMpsReconstructionBudget(stop)
                linearSourceSolvable(
                    SourceAttachment(source, common.config.problemSettings()),
                    common,
                    { witness ->
                        val shown = displayedMpsSourceWitness(witness, reconstruct, stop)
                        state.sourceWitness = shown
                        renderMpsSourceWitness(shown, reconstruct = false)
                    },
                    start.elapsedNow().inWholeMilliseconds,
                )
            }
        }

        override fun output(common: CommonOptions): OutputProtocol {
            val state = outputState
            return MpsOutput(
                sourceWitness = { state.sourceWitness },
                effectiveDeclarations = state.effectiveDeclarations,
                rowNames = state.rowNames,
            )
        }
    }
}

// A dropped entry changes the rows every engine and check reads, so the caller learns how many went and how
// to keep them.
private fun warnDroppedCoefficients(parsed: MpsModel, source: LinearSourceProblem, diagnostic: (String) -> Unit) {
    val threshold = source.semantics.effective.magnitudes?.smallCoefficient ?: return
    val rows = source.rows
    var dropped = 0L
    for ((index, row) in parsed.constraints.withIndex()) dropped += row.indices.size - rows[index].terms.size
    if (dropped == 0L) return
    diagnostic(
        "klause-cli: warning: dropped $dropped MPS constraint coefficients of magnitude at most " +
            "${threshold.numerator}/${threshold.denominator}; --source-small-coefficient 0 keeps them and " +
            "--source-small-coefficient <N> sets a higher or lower threshold",
    )
}

private class MpsOutputState(
    val effectiveDeclarations: Boolean = false,
    val rowNames: List<String> = emptyList(),
) {
    var sourceWitness: LinearSourceWitness? = null
}

private fun MpsModel.fitsMpsReconstructionBudget(stop: ExecutionControl): Boolean {
    if (variables.size > 4096) return false
    var remaining = 32768L - variables.size - objective.indices.size
    if (remaining < 0L) return false
    for (row in constraints) {
        stop.charge(1L)
        if (stop()) return false
        remaining -= row.indices.size.toLong() + 1L
        if (remaining < 0L) return false
    }
    return true
}

internal fun renderMpsSourceWitness(
    witness: LinearSourceWitness,
    reconstruct: Boolean,
    cancellation: ExecutionControl = ExecutionControl.Never,
): String {
    val shown = displayedMpsSourceWitness(witness, reconstruct, cancellation)
    val variables = shown.source.variables
    val values = shown.values
    return buildString {
        append("v")
        for (index in variables.indices) append(" ${variables[index].name}=${exactMpsNumber(values[index])}")
    }
}

// The point rendering prints: [witness], or its integral snap when that passes every original check without slack.
internal fun displayedMpsSourceWitness(
    witness: LinearSourceWitness,
    reconstruct: Boolean,
    cancellation: ExecutionControl = ExecutionControl.Never,
): LinearSourceWitness {
    val original = witness.values
    if (!reconstruct || original.size > 4096) return witness
    return checkedIntegralMpsSource(witness, original, cancellation) ?: witness
}

private fun checkedIntegralMpsSource(
    witness: LinearSourceWitness,
    original: List<BigFraction>,
    stop: ExecutionControl,
): LinearSourceWitness? {
    if (stop()) return null
    val variables = witness.source.variables
    var changed = false
    val candidate = original.mapIndexed { index, value ->
        stop.charge(1L)
        if (stop()) return null
        when {
            variables[index].integer || value.isZero -> value
            abs(value.toDouble()) <= 1e-12 -> BigFraction.ZERO.also { changed = true }
            value.den == BIG_ONE && value.num.fitsLong() -> value
            else -> return null
        }
    }
    if (!changed) return null
    val checked = witness.source.checkMpsWitness(candidate, stop) ?: return null
    return checked.takeIf { it.exact && it.objective == witness.objective }
}

internal class MpsOutput(
    private val sourceWitness: () -> LinearSourceWitness? = { null },
    private val effectiveDeclarations: Boolean = false,
    private val rowNames: List<String> = emptyList(),
) : BufferedBestOutput() {
    private fun exactSourceWitness(): Boolean? = sourceWitness()?.exact

    private var bestObjective: Long? = null
    private var linearSource: LinearSourceOutcome? = null
    private var nativeOptimumExact = false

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

    override fun onSolutionObjective(objective: Long?) {
        if (objective != null) bestObjective = objective
    }

    override val commentPrefix: String = "c"
    override val streamObjective: Boolean = true

    override fun formatObjective(objective: Long): String = objective.toString()

    override fun formatContinuousObjective(objective: Double): String = wholeOrDecimal(objective)

    override fun formatExactObjective(objective: BigFraction): String = exactMpsNumber(objective)

    // A tolerance witness states its largest source-unit violation; one beyond the absolute tolerance, which a row
    // admits on its equilibrated scale or the relative component admits, also prints a warning naming which can. The
    // witness lists the nonzero exponents of its rows that miss by more than the absolute tolerance, and none when no
    // such row has one, so a reader checks every other row against the absolute tolerance as written.
    override fun arithmeticWitnessPreamble(): List<String> {
        val witness = sourceWitness() ?: return emptyList()
        if (witness.exact) return listOf("c exact $sourceScope MPS source witness")
        val violation = witness.violation.toDouble()
        val lines = mutableListOf("c MPS source tolerance witness", "c sourceViolation=$violation")
        val exponents = witness.scaledRowExponents
        if (exponents.values.any { it != 0 }) {
            lines += "c feasibilityRowScale=${mpsFeasibilityRowScale(rowNames, exponents)}"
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
        is SourceValue.Rational -> exactMpsNumber(objective.value)
        is SourceValue.Algebraic -> objective.value.rational?.let(::exactMpsNumber)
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

        Verdict.UNBOUNDED, Verdict.UNKNOWN -> "s UNKNOWN"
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
        linearSource?.let { source ->
            if (best == null) return emptyList()
            if (verdict == Verdict.OPTIMAL && source.conclusion == LinearSourceConclusion.OPTIMAL) {
                // The incumbent lies within the optimality gap of a proved bound that need not be attained.
                source.gapBound?.let { bound ->
                    val direction = if (source.source.objective?.sense == ObjectiveSense.MAXIMIZE) "upper" else "lower"
                    return listOf("optimizationStatus=gap-optimum", "objectiveBoundDirection=$direction",
                        "objectiveBound=${exactMpsNumber(bound)}", "objectiveBoundStrict=false")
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
        val witnessQualification = when (exactSourceWitness()) {
            true -> "exact $sourceScope MPS source witness"
            false -> "MPS source tolerance witness"
            null -> null
        }
        val declarationQualification = if (effectiveDeclarations) {
            "MPS source scope=effective declaration defaults"
        } else null
        return listOfNotNull(declarationQualification, witnessQualification, cause)
            .joinToString("; ").ifEmpty { null }
    }

    private fun linearSourceReason(source: LinearSourceOutcome, cause: String?): String? {
        val declaration = if (effectiveDeclarations) "MPS source scope=effective declaration defaults" else null
        val witness = source.incumbent?.let {
            if (it.exact) "exact $sourceScope MPS source witness" else "MPS source tolerance witness"
        }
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
            )) "MPS numerical status under configured tolerances" else null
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
private fun exactMpsNumber(value: BigFraction): String {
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
