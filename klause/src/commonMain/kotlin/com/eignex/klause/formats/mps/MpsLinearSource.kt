package com.eignex.klause.formats.mps

import com.eignex.klause.formats.CapturedMipSource
import com.eignex.klause.formats.MipCoefficientFilter
import com.eignex.klause.formats.MipColumn
import com.eignex.klause.formats.MipObjective
import com.eignex.klause.formats.MipParsedModel
import com.eignex.klause.formats.MipRow
import com.eignex.klause.formats.MipTerms
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.captureLinear
import com.eignex.klause.formats.sourceNumberCheckpoint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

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
): CapturedMipSource? = parsedMip(policy, cancellation).captureLinear(policy, cancellation)

// The model as its source reads it. Written numbers replace their binary64 projections where the parser retained them,
// and a written bound or row side that reaches the infinity marker of `policy` is absent.
internal fun MpsModel.parsedMip(policy: EffectiveSourceSemantics, cancellation: ExecutionControl): MipParsedModel {
    val written = extensions
    if (written != null) {
        val names = variables.mapTo(HashSet(variables.size)) { it.name }
        if (!names.containsAll(written.semiColumns)) lowerError("missing semi-continuous column")
        if (!names.containsAll(written.binaryColumns)) lowerError("missing binary column")
    }
    val reading = MpsReading(this, policy.effectiveMpsMagnitudes(), cancellation.sourceNumberCheckpoint())
    return MipParsedModel(
        columns = ReadOnceList(variables.size, reading::column),
        rows = ReadOnceList(constraints.size, reading::row),
        objective = if (embeddedObjectiveSense == null) null else reading.objective(),
        sense = sense,
        relations = written?.orderedSets.orEmpty() + written?.general.orEmpty(),
        functions = written?.functions.orEmpty(),
        expressions = written?.expressions,
        formatError = ::mpsError,
        modelError = ::lowerError,
        coefficients = reading.coefficients,
    )
}

private fun lowerError(message: String): Nothing = throw MpsLoweringException(message)

// Entries built as they are read, so a capture holds no second copy of a large model.
private class ReadOnceList<T>(override val size: Int, private val entry: (Int) -> T) : AbstractList<T>() {
    override fun get(index: Int): T = entry(index)
}

private class MpsReading(
    private val model: MpsModel,
    magnitudes: SourceMagnitudes,
    private val checkpoint: (Long) -> Unit,
) {
    val coefficients = MpsCoefficientFilter(magnitudes)
    private val infinite = magnitudes.infiniteBound.fraction()
    private val largestFinite = maxDoubleStrictlyBelow(infinite)
    private val numbers = model.sourceNumbers()
    private val origins = model.sourceBinaryRanges()
    private val semiColumns = model.extensions?.semiColumns.orEmpty()
    private val binaryColumns = buildSet<String> {
        model.extensions?.binaryColumns?.let(::addAll)
        model.extensions?.general?.forEach { addAll(it.binaryColumns) }
    }

    fun column(index: Int): MipColumn {
        val variable = model.variables[index]
        val binary = variable.name in binaryColumns
        val origin = origins?.get(index) ?: MpsRangeOrigin.LITERAL
        val lower: SourceNumber?
        val upper: SourceNumber?
        val explicit: Boolean
        if (numbers != null) {
            val (first, second) = numbers.variableBounds[index]
            lower = finite(first)
            upper = if (second === first) lower else finite(second)
            explicit = numbers.explicitVariableRanges[index]
        } else {
            val literal = origin == MpsRangeOrigin.LITERAL
            lower = if (literal) variable.lower.toVariableLowerSource()?.source else finite(variable.lower)
            upper = when {
                literal -> variable.upper.toVariableUpperSource()?.source
                variable.upper == variable.lower -> lower
                else -> finite(variable.upper)
            }
            explicit = origin != MpsRangeOrigin.IMPLICIT
        }
        return MipColumn(
            variable.name, variable.integer, binary, semi = variable.name in semiColumns,
            undeclared = !explicit && !binary, lower, upper,
        )
    }

    fun row(index: Int): MipRow {
        val row = model.constraints[index]
        val indicator = row.indicator?.let { LinearSourceIndicator(it.column, it.whenOne) }
        if (numbers == null) {
            val lower = finite(row.lower)
            val upper = if (row.upper == row.lower) lower else finite(row.upper)
            return MipRow(row.name, MipTerms.Binary64(row.indices, row.coeffs), lower, upper, indicator)
        }
        val (first, second) = numbers.constraintBounds[index]
        val lower = finite(first)
        val upper = if (second === first) lower else finite(second)
        val terms = MipTerms.Written(row.indices, numbers.constraintCoefficients[index].map { it.source })
        return MipRow(row.name, terms, lower, upper, indicator)
    }

    // The reader adds up repeated columns, and an objective coefficient written as zero stays a term.
    fun objective(): MipObjective {
        val objective = model.objective
        if (numbers == null) {
            val constant = MpsSourceNumber.ieee(objective.constant).source
            return MipObjective(MipTerms.Binary64(objective.indices, objective.coeffs), constant, omitsZeros = false)
        }
        val terms = MipTerms.Written(objective.indices, numbers.objectiveCoefficients.map { it.source })
        return MipObjective(terms, numbers.objectiveConstant.source, omitsZeros = false)
    }

    private fun finite(value: Double?): SourceNumber? {
        if (value == null || value.isInfinite()) return null
        require(!value.isNaN()) { "MPS source number must be finite" }
        return if (abs(value) <= largestFinite) SourceNumber.ofDouble(value) else null
    }

    private fun finite(number: MpsSourceNumber?): SourceNumber? =
        number.finiteMps(infinite, checkpoint)?.let { SourceNumber.of(it) }
}

internal class MpsCoefficientFilter(magnitudes: SourceMagnitudes) : MipCoefficientFilter {
    private val small = magnitudes.smallCoefficient.fraction()
    private val large = magnitudes.largeCoefficient?.fraction()
    private val dropsSmall = small.signum() > 0
    private val smallBelowOne = small < BigFraction.ONE
    private val negativeSmall = small.negated()
    private val negativeLarge = large?.negated()
    private val largeMaxKeptDouble = large?.let(::maxDoubleStrictlyBelow) ?: Double.POSITIVE_INFINITY
    private val smallMaxDroppedDouble = if (dropsSmall) maxDoubleAtMost(small) else -1.0

    // Finite doubles are totally ordered and discrete, so `largeMaxKeptDouble` and `smallMaxDroppedDouble` partition
    // them as the exact thresholds do.
    override fun keeps(coefficient: Double, column: String, row: String): Boolean {
        require(coefficient.isFinite()) { "MPS source number must be finite" }
        val magnitude = abs(coefficient)
        if (large != null && magnitude > largeMaxKeptDouble) tooLarge(column, row)
        return !dropsSmall || magnitude > smallMaxDroppedDouble
    }

    override fun keeps(coefficient: BigFraction, column: String, row: String): Boolean {
        val sign = coefficient.signum()
        val limit = if (sign < 0) negativeLarge else large
        if (limit != null && (if (sign < 0) coefficient <= limit else coefficient >= limit)) tooLarge(column, row)
        return when {
            !dropsSmall -> true
            smallBelowOne && coefficient.isInteger -> sign != 0
            sign < 0 -> coefficient < negativeSmall
            else -> coefficient > small
        }
    }

    private fun tooLarge(column: String, row: String): Nothing = lowerError(
        "coefficient of '$column' in row '$row' reaches the large coefficient threshold $large; raise or lift it " +
            "with `largeCoefficient` (--source-large-coefficient <N>|none)",
    )
}

private fun maxDoubleStrictlyBelow(limit: BigFraction): Double {
    if (limit.signum() <= 0) return -1.0
    var candidate = limit.toDouble()
    if (candidate.isInfinite()) return Double.POSITIVE_INFINITY
    while (candidate >= 0.0) {
        val exact = BigFraction.ofDouble(candidate) ?: break
        if (exact < limit) break
        if (candidate == 0.0) return -1.0
        candidate = candidate.nextDown()
    }
    while (candidate < Double.MAX_VALUE) {
        val up = candidate.nextUp()
        val exact = BigFraction.ofDouble(up) ?: break
        if (exact >= limit) break
        candidate = up
    }
    return candidate
}

private fun maxDoubleAtMost(limit: BigFraction): Double {
    if (limit.signum() < 0) return -1.0
    var candidate = limit.toDouble()
    if (candidate.isInfinite()) return Double.POSITIVE_INFINITY
    while (candidate > 0.0) {
        val exact = BigFraction.ofDouble(candidate) ?: break
        if (exact <= limit) break
        candidate = candidate.nextDown()
    }
    while (candidate < Double.MAX_VALUE) {
        val up = candidate.nextUp()
        val exact = BigFraction.ofDouble(up) ?: break
        if (exact > limit) break
        candidate = up
    }
    return candidate
}
