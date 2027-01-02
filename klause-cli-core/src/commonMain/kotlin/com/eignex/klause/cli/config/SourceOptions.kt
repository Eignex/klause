package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.usageError
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs

@InternalKlauseApi
data class SourceOptions(
    val linearToleranceEnvelope: Boolean = false,
    val absoluteTolerance: SemanticRational? = null,
    val relativeTolerance: SemanticRational? = null,
    val absoluteOptimalityTolerance: SemanticRational? = null,
    val relativeOptimalityTolerance: SemanticRational? = null,
    val infiniteBound: SemanticRational? = null,
    val smallCoefficient: SemanticRational? = null,
    val largeCoefficient: SemanticRational? = null,
    val unlimitedCoefficients: Boolean = false,
)

internal fun resolveSourceOverrides(
    declared: SourceSemantics,
    options: CliOptions,
): Pair<SemanticOverrides, EffectiveSourceSemantics> {
    var resolved = options.semanticOverrides
    val fields = options.sourceOptions
    val exact = options.exact
    require(!exact || !options.numerical) { "--numerical conflicts with --exact" }
    if (options.numerical && declared.feasibilityTolerance?.isExact == true && resolved.feasibilityTolerance == null) {
        resolved = resolved.copy(feasibilityTolerance = numericalSourceTolerance)
    }
    require(!fields.linearToleranceEnvelope || declared.format == SourceFormat.MPS) {
        "linear tolerance envelopes require an MPS source"
    }
    if (fields.absoluteTolerance != null || fields.relativeTolerance != null) {
        val tolerance = resolved.feasibilityTolerance ?: if (exact && declared.feasibilityTolerance != null) {
            SourceTolerance()
        } else declared.feasibilityTolerance
        require(tolerance != null) { "source feasibility tolerance does not apply to ${declared.format}" }
        resolved = resolved.copy(feasibilityTolerance = SourceTolerance(
            fields.absoluteTolerance ?: tolerance.absolute,
            fields.relativeTolerance ?: tolerance.relative,
        ))
    }
    if (fields.absoluteOptimalityTolerance != null || fields.relativeOptimalityTolerance != null) {
        val gap = resolved.optimalityTolerance ?: if (exact && declared.optimalityTolerance != null) {
            OptimalityTolerance()
        } else declared.optimalityTolerance
        require(gap != null) { "source optimality tolerance does not apply to ${declared.format}" }
        resolved = resolved.copy(optimalityTolerance = OptimalityTolerance(
            fields.absoluteOptimalityTolerance ?: gap.absolute,
            fields.relativeOptimalityTolerance ?: gap.relative,
        ))
    }
    if (fields.infiniteBound != null || fields.smallCoefficient != null || fields.largeCoefficient != null ||
        fields.unlimitedCoefficients
    ) {
        val declaredMagnitudes = resolved.magnitudes ?: declared.magnitudes
        require(declaredMagnitudes != null) { "source magnitude thresholds do not apply to ${declared.format}" }
        // A zero tolerance starts from no coefficient thresholds, as the resolved policy does.
        val exactRows = exact || (resolved.feasibilityTolerance ?: declared.feasibilityTolerance)?.isExact == true
        val magnitudes = if (exactRows) SourceMagnitudes(declaredMagnitudes.infiniteBound) else declaredMagnitudes
        resolved = resolved.copy(magnitudes = SourceMagnitudes(
            fields.infiniteBound ?: magnitudes.infiniteBound,
            fields.smallCoefficient ?: magnitudes.smallCoefficient,
            if (fields.unlimitedCoefficients) null else fields.largeCoefficient ?: magnitudes.largeCoefficient,
        ))
    }
    if (exact) {
        require((fields.absoluteTolerance == null || fields.absoluteTolerance == SemanticRational.ZERO) &&
            (fields.relativeTolerance == null || fields.relativeTolerance == SemanticRational.ZERO)
        ) {
            "positive source feasibility tolerance conflicts with --exact"
        }
        require(
            (fields.absoluteOptimalityTolerance ?: SemanticRational.ZERO) == SemanticRational.ZERO &&
                (fields.relativeOptimalityTolerance ?: SemanticRational.ZERO) == SemanticRational.ZERO,
        ) {
            "positive source optimality tolerance conflicts with --exact"
        }
        resolved = resolved.copy(
            floats = if (declared.floats == null) resolved.floats else FloatSemantics.Continuous,
            feasibilityTolerance = if (declared.feasibilityTolerance == null) resolved.feasibilityTolerance
            else SourceTolerance(),
            optimalityTolerance = if (declared.optimalityTolerance == null) resolved.optimalityTolerance
            else OptimalityTolerance(),
        )
    }
    return resolved to declared.resolve(resolved)
}

internal fun integerBound(raw: String): BoundOverride<Long> = if (raw == "open") BoundOverride.Open else {
    BoundOverride.Value(raw.toLongOrNull() ?: usageError("integer declaration bounds expect a Long or open"))
}

internal fun realBound(raw: String): BoundOverride<SemanticRational> =
    if (raw == "open") BoundOverride.Open else BoundOverride.Value(semanticNumber(raw))

@InternalKlauseApi
fun semanticNumber(raw: String): SemanticRational = try {
    val fraction = raw.split('/')
    if (fraction.size == 2) {
        SemanticRational.of(parseBigInt(fraction[0]), parseBigInt(fraction[1]))
    } else {
        require(fraction.size == 1 && SEMANTIC_DECIMAL.matches(raw)) { "expected an exact decimal or rational" }
        val parts = raw.lowercase().split('e')
        val mantissa = parts[0]
        val exponent = if (parts.size == 1) 0L else requireNotNull(parts[1].toLongOrNull())
        val unsigned = mantissa.removePrefix("-").removePrefix("+")
        val dot = unsigned.indexOf('.')
        val places = if (dot < 0) 0 else unsigned.length - dot - 1
        require(exponent >= Long.MIN_VALUE + places) { "decimal exponent is outside the input representation" }
        val scale = exponent - places
        require(scale in -MAX_SEMANTIC_DECIMAL_SCALE..MAX_SEMANTIC_DECIMAL_SCALE) {
            "decimal exponent exceeds the source-option representation; use a rational"
        }
        var numerator = parseBigInt(unsigned.replace(".", ""))
        if (mantissa.startsWith('-')) numerator = -numerator
        var power = BIG_ONE
        repeat(abs(scale).toInt()) { power *= bigIntOf(10) }
        if (scale >= 0) SemanticRational.of(numerator * power) else SemanticRational.of(numerator, power)
    }
} catch (error: IllegalArgumentException) {
    usageError("invalid source-semantic number `$raw`: ${error.message.orEmpty()}")
}

private val SEMANTIC_DECIMAL = Regex("[+-]?(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
