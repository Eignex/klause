package com.eignex.klause.formats.mps

import com.eignex.klause.formats.SourceNumberInterrupted
import com.eignex.klause.formats.captureSemiRange
import com.eignex.klause.formats.sourceNumberCheckpoint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal class CapturedMpsLinearSource(
    val source: LinearSourceProblem,
    val droppedCoefficients: Long,
)

internal class CapturedMpsQuadraticSource(
    val source: QuadraticSourceProblem,
    val droppedCoefficients: Long,
)

/**
 * Capture MPS numbers and effective declarations before constructing an engine view.
 * A parsed model defaults to its parse overrides. Changing between zero and positive tolerance requires reparsing.
 * Returns null when [cancellation] interrupts the capture; no partial source escapes.
 */
fun MpsModel.toLinearSourceProblem(
    semanticOverrides: SemanticOverrides = captureOverrides,
    cancellation: ExecutionControl = ExecutionControl.Never,
): LinearSourceProblem? {
    if (cancellation()) return null
    if (hasFunctionConstraints) throw MpsLoweringException("function constraints require deferred preparation")
    when (rawQuadratics?.resolve(cancellation)) {
        null, MpsQuadraticResolution.Empty -> Unit
        MpsQuadraticResolution.Cancelled -> return null
        is MpsQuadraticResolution.Resolved ->
            throw MpsLoweringException("quadratic terms require MpsModel.toProblem or SourceAttachment")
    }
    return captureLinearSource(resolveCapture(semanticOverrides), cancellation)?.source
}

/**
 * Check declaration-order coordinates against a captured MPS source and its resolved tolerance.
 * Returns null for a rejected point or an interrupted check.
 */
fun LinearSourceProblem.checkMpsWitness(
    values: List<BigFraction>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): LinearSourceWitness? {
    require(semantics.declared.format == SourceFormat.MPS) { "MPS witness checking requires an MPS source" }
    return (checkLinearSourceWitness(this, values, cancellation) as? LinearSourceCheck.Accepted)?.witness
}

internal fun MpsModel.captureLinearSource(
    policy: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
): CapturedMpsLinearSource? = try {
    captureLinearSourceUnchecked(policy, cancellation)
} catch (_: SourceNumberInterrupted) {
    null
}

private fun MpsModel.captureLinearSourceUnchecked(
    policy: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
): CapturedMpsLinearSource? {
    if (cancellation()) return null
    val checkpoint = cancellation.sourceNumberCheckpoint()
    val numbers = sourceNumbers()
    val binaryNames = buildSet {
        extensions?.binaryColumns?.let(::addAll)
        extensions?.general?.forEach { addAll(it.binaryColumns) }
    }
    val bounds = effectiveVariableBounds(policy, numbers, cancellation, binaryNames) ?: return null
    val magnitudes = policy.effectiveMpsMagnitudes()
    val infinite = magnitudes.infiniteBound.fraction()
    val coefficients = MpsRowCoefficientPolicy(magnitudes)
    val declarations = ArrayList<LinearSourceVariable>(variables.size)
    val extensionRows = ArrayList<LinearSourceExtension>()
    val semiColumns = extensions?.semiColumns.orEmpty()
    val binaryColumns = binaryNames.takeIf { it.isNotEmpty() }?.let { HashSet<Int>(it.size) }
    for ((index, variable) in variables.withIndex()) {
        if (cancellation.stoppedAfter()) return null
        val (lower, upper) = bounds[index]
        val lowerValue = lower.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
        val upperValue = if (upper === lower) lowerValue
        else upper.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
        val declaration = LinearSourceVariable(variable.name, variable.integer, lowerValue, upperValue)
        declarations += when (variable.name) {
            in binaryNames -> {
                if (variable.name in semiColumns) {
                    throw MpsLoweringException("a binary column cannot be semi-continuous")
                }
                checkNotNull(binaryColumns).add(index)
                declaration.copy(
                    integer = true,
                    lower = maxOf(lowerValue ?: SemanticRational.ZERO, SemanticRational.ZERO),
                    upper = minOf(upperValue ?: SemanticRational.ONE, SemanticRational.ONE),
                )
            }

            in semiColumns -> declaration.captureSemiRange(index, extensionRows) { throw MpsLoweringException(it) }
            else -> declaration
        }
    }
    var droppedCoefficients = 0L
    val rows = ArrayList<LinearSourceRow>(constraints.size)
    for ((index, row) in constraints.withIndex()) {
        if (cancellation.stoppedAfter()) return null
        val decimals = numbers?.constraintCoefficients?.get(index)
        val terms = ArrayList<LinearSourceTerm>(row.indices.size)
        for (entry in row.indices.indices) {
            if (cancellation.stoppedAfter()) return null
            val fraction = if (decimals == null) row.coeffs[entry].binaryMpsFraction()
            else decimals[entry].fraction(checkpoint)
            val coefficient = coefficients.retained(fraction, variables[row.indices[entry]].name, row.name)
            if (coefficient == null) {
                droppedCoefficients++
                continue
            }
            terms += LinearSourceTerm(row.indices[entry], coefficient)
        }
        val (lower, upper) = numbers?.constraintBounds?.get(index)
            ?: (row.lower.toRowBoundSource() to row.upper.toRowBoundSource())
        val lowerValue = lower.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
        val upperValue = if (upper === lower) lowerValue
        else upper.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
        rows += LinearSourceRow(
            terms, lowerValue, upperValue,
            row.indicator?.let { LinearSourceIndicator(it.column, it.whenOne) },
        )
    }
    val original = objective
    val objective = if (original.name.isEmpty() && original.indices.isEmpty() &&
        extensions?.expressions?.objective == null
    ) null else {
        val terms = ArrayList<LinearSourceTerm>(original.indices.size)
        for (entry in original.indices.indices) {
            if (cancellation.stoppedAfter()) return null
            val fraction = numbers?.objectiveCoefficients?.get(entry)?.fraction(checkpoint)
                ?: original.coeffs[entry].binaryMpsFraction()
            terms += LinearSourceTerm(original.indices[entry], SemanticRational.fromFraction(fraction))
        }
        val constant = numbers?.objectiveConstant?.fraction(checkpoint) ?: original.constant.binaryMpsFraction()
        LinearSourceObjective(terms, SemanticRational.fromFraction(constant), sense)
    }
    if (cancellation()) return null
    if (!captureExtensions(extensionRows, cancellation)) return null
    val source = LinearSourceProblem(declarations, rows, objective, policy, binaryColumns.orEmpty(), extensionRows)
        .takeUnless { cancellation() } ?: return null
    return CapturedMpsLinearSource(source, droppedCoefficients)
}

private fun Double.binaryMpsFraction(): BigFraction = requireNotNull(BigFraction.ofDouble(this)) {
    "MPS source number must be finite"
}

private fun MpsModel.captureExtensions(
    target: MutableList<LinearSourceExtension>,
    cancellation: ExecutionControl,
): Boolean {
    val written = extensions ?: return true
    val indices = HashMap<String, Int>(variables.size)
    for ((index, variable) in variables.withIndex()) {
        if (cancellation.stoppedAfter()) return false
        indices[variable.name] = index
    }
    if (written.semiColumns.any { it !in indices }) throw MpsLoweringException("missing semi-continuous column")
    if (written.binaryColumns.any { it !in indices }) throw MpsLoweringException("missing binary column")
    for (set in written.orderedSets) {
        val record = "ordered set '${set.name}'"
        val captured = set.capture(
            column = { name -> indices.extensionColumn(name, record) },
            cancellation = cancellation,
            error = ::mpsError,
        ) ?: return false
        target += captured
    }
    for (constraint in written.general) {
        if (cancellation.stoppedAfter()) return false
        val captured = constraint.capture(
            column = { name -> indices.extensionColumn(name, "general constraint") },
            cancellation = cancellation,
            error = ::mpsError,
        ) ?: return false
        target += captured
    }
    return true
}

internal class MpsRowCoefficientPolicy(magnitudes: SourceMagnitudes) {
    private val small = magnitudes.smallCoefficient.fraction()
    private val large = magnitudes.largeCoefficient?.fraction()
    private val dropsSmall = small.signum() > 0
    private val smallBelowOne = small < BigFraction.ONE
    private val negativeSmall = small.negated()
    private val negativeLarge = large?.negated()

    // Null represents a coefficient the source policy reads as zero.
    fun retained(fraction: BigFraction, term: String, row: String): SemanticRational? {
        if (large == null && !dropsSmall) return SemanticRational.fromFraction(fraction)
        val sign = fraction.signum()
        val limit = if (sign < 0) negativeLarge else large
        if (limit != null && (if (sign < 0) fraction <= limit else fraction >= limit)) {
            throw MpsLoweringException(
                "coefficient of '$term' in row '$row' reaches the large coefficient threshold " +
                    "$large; raise or lift it with `largeCoefficient` " +
                    "(--source-large-coefficient <N>|none)",
            )
        }
        val drop = when {
            !dropsSmall -> false
            smallBelowOne && fraction.isInteger -> sign == 0
            sign < 0 -> fraction >= negativeSmall
            else -> fraction <= small
        }
        return if (drop) null else SemanticRational.fromFraction(fraction)
    }
}

private fun Map<String, Int>.extensionColumn(name: String, record: String): Int =
    this[name] ?: throw MpsLoweringException("$record refers to missing column '$name'")
