package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.signum

/** Syntax owner of a source model; this identity selects no execution mechanism. */
enum class SourceFormat {
    /** Programmatically constructed engine-neutral models. */
    IR,

    /** Typed schema declarations. */
    SCHEMA,

    /** FlatZinc source syntax. */
    FLATZINC,

    /** SMT-LIB source syntax. */
    SMTLIB,

    /** MPS decimal linear models. */
    MPS,

    /** XCSP3 integer constraint syntax. */
    XCSP3,

    /** OPB and WBO pseudo-Boolean syntax. */
    OPB,

    /** DIMACS conjunctive normal form. */
    DIMACS,

    /** Weighted conjunctive normal form. */
    WCNF,

    /** Algebraic LP model syntax. */
    LP,

    /** AMPL nonlinear model file syntax. */
    AMPL_NL,
}

/** Interpretation of real literals before any numerical execution projection. */
enum class NumericAuthority {
    /** Exact values explicitly supplied by the model producer. */
    EXACT_VALUES,

    /** Exact rational interpretation of parsed binary64 values. */
    BINARY64_LITERALS,

    /** Exact rational interpretation of decimal source tokens. */
    DECIMAL_LITERALS,

    /** Exact rational interpretation of rational source terms. */
    RATIONAL_LITERALS,
}

/** Default range of an integer declaration with no source range; null endpoints remain open. */
data class UndeclaredIntegerBounds(
    /** Inclusive lower endpoint, or null for no lower bound. */
    val lower: Long? = null,
    /** Inclusive upper endpoint, or null for no upper bound. */
    val upper: Long? = null,
) {
    init {
        require(lower == null || upper == null || lower <= upper) { "integer lower bound exceeds upper bound" }
    }
}

/** Default range of a real declaration with no source range; null endpoints remain open. */
data class UndeclaredRealBounds(
    /** Inclusive finite lower endpoint, or null for no lower bound. */
    val lower: SemanticRational? = null,
    /** Inclusive finite upper endpoint, or null for no upper bound. */
    val upper: SemanticRational? = null,
) {
    init {
        require(lower == null || upper == null || lower <= upper) { "real lower bound exceeds upper bound" }
    }
}

/** Declared interpretation of float variables, independent of their execution owner. */
sealed interface FloatSemantics {
    /** Continuous values under the source's numeric authority. */
    data object Continuous : FloatSemantics
}

/**
 * Source feasibility slack `max(absolute, relative * scale)`. For a row, scale is the maximum
 * of the finite bound magnitude and the sum of absolute term activities; for a variable bound
 * it is the finite bound magnitude. A zero relative component makes the slack the same absolute
 * amount at every magnitude. Integrality is checked exactly, independently of this slack.
 */
data class SourceTolerance(
    /** Minimum permitted absolute slack in source units. */
    val absolute: SemanticRational = SemanticRational.ZERO,
    /** Permitted slack relative to the checked source scale. */
    val relative: SemanticRational = SemanticRational.ZERO,
) {
    init {
        require(absolute.numerator.signum() >= 0) { "absolute tolerance must be nonnegative" }
        require(relative.numerator.signum() >= 0) { "relative tolerance must be nonnegative" }
    }

    /** Whether no source feasibility slack is permitted: both components are zero. */
    val isExact: Boolean get() = absolute.numerator.isZero() && relative.numerator.isZero()

    // The absolute component, or the relative one when there is no absolute slack.
    @InternalKlauseApi
    fun leadingSlack(): Double = absolute.toDouble().takeIf { it > 0.0 } ?: relative.toDouble()
}

/**
 * Source optimality gap `max(absolute, relative * scale)`, with two uses.
 *
 * Optimization ends when a proved objective bound `b` lies within the gap of the incumbent value `z`:
 * `abs(z - b) <= max(absolute, relative * abs(z))` in source units, whatever the objective direction, and the
 * incumbent is reported optimal together with `b`. Two evaluations of one point's objective agree when
 * `abs(v - p) <= max(absolute, relative * scale)`, where `scale` is the sum of the absolute objective term
 * activities at that point, constant excluded. Zero in both components requires a closed bound and equal values,
 * and a zero feasibility tolerance makes the effective gap zero.
 */
data class OptimalityTolerance(
    /** Minimum permitted objective difference in source units. */
    val absolute: SemanticRational = SemanticRational.ZERO,
    /** Permitted objective difference relative to the incumbent magnitude, below one. */
    val relative: SemanticRational = SemanticRational.ZERO,
) {
    init {
        require(absolute.numerator.signum() >= 0) { "absolute optimality tolerance must be nonnegative" }
        require(relative.numerator.signum() >= 0) { "relative optimality tolerance must be nonnegative" }
        // Below one, the least bound that closes the gap rises with the incumbent, so a search that tightens its
        // cutoff as the incumbent improves never needs a bound an earlier cutoff did not prove.
        require(relative < SemanticRational.ONE) { "relative optimality tolerance must be below one" }
    }

    /** Whether objective values must be equal: both components are zero. */
    val isExact: Boolean get() = absolute.numerator.isZero() && relative.numerator.isZero()
}

/**
 * Magnitude conventions of a numeric source. A bound or row side of magnitude at least [infiniteBound] is
 * absent. A constraint coefficient of magnitude at most [smallCoefficient] is zero, and one of magnitude at
 * least [largeCoefficient] is rejected; null admits every magnitude. Objective coefficients are read as written.
 * The coefficient thresholds are numerical policy: a zero feasibility tolerance switches them off unless the
 * caller supplies its own.
 */
data class SourceMagnitudes(
    /** Least magnitude at which a bound or row side is infinite. */
    val infiniteBound: SemanticRational,
    /** Greatest constraint coefficient magnitude read as zero. */
    val smallCoefficient: SemanticRational = SemanticRational.ZERO,
    /** Least constraint coefficient magnitude that is rejected, or null for no limit. */
    val largeCoefficient: SemanticRational? = null,
) {
    init {
        require(infiniteBound.numerator.signum() > 0) { "infinite bound threshold must be positive" }
        require(smallCoefficient.numerator.signum() >= 0) { "small coefficient threshold must be nonnegative" }
        require(largeCoefficient == null || largeCoefficient > smallCoefficient) {
            "large coefficient threshold must exceed the small coefficient threshold"
        }
    }
}

// Slack of the formats that accept numerical results by default. It is absolute only, so a row's slack does not
// grow with the magnitude of its terms; a caller who wants a scale-dependent slack overrides the relative part.
@InternalKlauseApi
val numericalSourceTolerance: SourceTolerance = SourceTolerance(
    absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L)),
)

// Optimality gap of the same formats. Its absolute floor is a separate constant equal to the default absolute
// feasibility slack, the amount by which an accepted point's rows, and so a small objective, are already uncertain.
@InternalKlauseApi
val numericalOptimalityTolerance: OptimalityTolerance = OptimalityTolerance(
    absolute = numericalSourceTolerance.absolute,
    relative = SemanticRational.of(BIG_ONE, bigIntOf(10_000L)),
)

/**
 * Declared source defaults. Optional policies are absent when that semantic has no meaning
 * for the source. Bounds apply only to declarations without their own range.
 * This value contains no engine, theory, route or resource policy.
 */
data class SourceSemantics(
    /** Originating source syntax. */
    val format: SourceFormat,
    /** Authority of numeric source values. */
    val numericAuthority: NumericAuthority = NumericAuthority.EXACT_VALUES,
    /** Float interpretation, or null when the source has no configurable float interpretation. */
    val floats: FloatSemantics? = null,
    /** Default undeclared integer range, or null when integer declarations require a range. */
    val undeclaredIntegers: UndeclaredIntegerBounds? = null,
    /** Default undeclared real range, or null when real declarations require a range. */
    val undeclaredReals: UndeclaredRealBounds? = null,
    /** Source feasibility slack; zero components require exact checking, null makes this inapplicable. */
    val feasibilityTolerance: SourceTolerance? = null,
    /** Canonicalization of absent optional values, or null when the source has no optional values. */
    val pinAbsentOptionalValues: Boolean? = null,
    /** Numerical optimality gap; zero components require equal objective values, null makes this inapplicable. */
    val optimalityTolerance: OptimalityTolerance? = null,
    /** Infinity and coefficient magnitude conventions, or null when the source reads every number literally. */
    val magnitudes: SourceMagnitudes? = null,
) {
    /** Resolve caller semantics before lowering, rejecting every inapplicable override. */
    fun resolve(overrides: SemanticOverrides = SemanticOverrides()): EffectiveSourceSemantics {
        require(overrides.floats == null || floats != null) { "float interpretation does not apply to $format" }
        require(overrides.undeclaredIntegers == null || undeclaredIntegers != null) {
            "undeclared integer bounds do not apply to $format"
        }
        require(overrides.undeclaredReals == null || undeclaredReals != null) {
            "undeclared real bounds do not apply to $format"
        }
        require(overrides.feasibilityTolerance == null || feasibilityTolerance != null) {
            "feasibility tolerance does not apply to $format"
        }
        require(overrides.pinAbsentOptionalValues == null || pinAbsentOptionalValues != null) {
            "absent optional values do not apply to $format"
        }
        require(overrides.optimalityTolerance == null || optimalityTolerance != null) {
            "optimality tolerance does not apply to $format"
        }
        require(overrides.magnitudes == null || magnitudes != null) {
            "magnitude thresholds do not apply to $format"
        }
        return EffectiveSourceSemantics(
            declared = this,
            effective = copy(
                floats = overrides.floats ?: floats,
                undeclaredIntegers = overrides.undeclaredIntegers?.let { bounds ->
                    UndeclaredIntegerBounds(
                        bounds.lower.resolveEndpoint(undeclaredIntegers?.lower),
                        bounds.upper.resolveEndpoint(undeclaredIntegers?.upper),
                    )
                } ?: undeclaredIntegers,
                undeclaredReals = overrides.undeclaredReals?.let { bounds ->
                    UndeclaredRealBounds(
                        bounds.lower.resolveEndpoint(undeclaredReals?.lower),
                        bounds.upper.resolveEndpoint(undeclaredReals?.upper),
                    )
                } ?: undeclaredReals,
                feasibilityTolerance = overrides.feasibilityTolerance ?: feasibilityTolerance,
                pinAbsentOptionalValues = overrides.pinAbsentOptionalValues ?: pinAbsentOptionalValues,
                optimalityTolerance = effectiveOptimality(overrides),
                magnitudes = effectiveMagnitudes(overrides),
            ),
        )
    }

    // Exact feasibility certifies exactly, so its objective values must agree exactly too: the declared gap becomes
    // zero, and a caller's positive gap beside exact feasibility is a contradiction.
    private fun effectiveOptimality(overrides: SemanticOverrides): OptimalityTolerance? {
        val feasibility = overrides.feasibilityTolerance ?: feasibilityTolerance
        val gap = overrides.optimalityTolerance ?: optimalityTolerance ?: return null
        if (feasibility != null && !feasibility.isExact) return gap
        require(overrides.optimalityTolerance?.isExact != false) {
            "a positive optimality tolerance requires a positive feasibility tolerance"
        }
        return OptimalityTolerance()
    }

    // Exact feasibility reads every written coefficient, so only a caller's own thresholds apply beside it.
    private fun effectiveMagnitudes(overrides: SemanticOverrides): SourceMagnitudes? {
        overrides.magnitudes?.let { return it }
        val declared = magnitudes ?: return null
        val feasibility = overrides.feasibilityTolerance ?: feasibilityTolerance
        return if (feasibility?.isExact == true) SourceMagnitudes(declared.infiniteBound) else declared
    }
}

/** Explicit endpoint replacement, including opening an endpoint that a format bounds by default. */
sealed interface BoundOverride<out T> {
    /** Leave the endpoint unbounded. */
    data object Open : BoundOverride<Nothing>

    /** Replace the endpoint with the supplied source value. */
    data class Value<T>(
        /** Inclusive source endpoint. */
        val value: T,
    ) : BoundOverride<T>
}

/** Independent range endpoint replacements; null preserves that endpoint's declared default. */
data class BoundsOverride<T>(
    /** Replacement lower endpoint. */
    val lower: BoundOverride<T>? = null,
    /** Replacement upper endpoint. */
    val upper: BoundOverride<T>? = null,
)

private fun <T> BoundOverride<T>?.resolveEndpoint(default: T?): T? = when (this) {
    null -> default
    BoundOverride.Open -> null
    is BoundOverride.Value -> value
}

/** Uniform caller replacements for applicable source policies; null leaves a policy unchanged. */
data class SemanticOverrides(
    /** Replacement float interpretation. */
    val floats: FloatSemantics? = null,
    /** Replacement default integer endpoints, including explicit opening. */
    val undeclaredIntegers: BoundsOverride<Long>? = null,
    /** Replacement default real endpoints, including explicit opening. */
    val undeclaredReals: BoundsOverride<SemanticRational>? = null,
    /** Replacement absolute and relative source feasibility slack. */
    val feasibilityTolerance: SourceTolerance? = null,
    /** Replacement absent-value canonicalization. */
    val pinAbsentOptionalValues: Boolean? = null,
    /** Replacement absolute and relative optimality gap. */
    val optimalityTolerance: OptimalityTolerance? = null,
    /** Replacement infinity and coefficient magnitude conventions. */
    val magnitudes: SourceMagnitudes? = null,
)

/** Declared defaults and the effective caller contract retained with a lowered source and its results. */
class EffectiveSourceSemantics @InternalKlauseApi constructor(
    /** Original format defaults. */
    val declared: SourceSemantics,
    /** Semantics used to lower and check this source. */
    val effective: SourceSemantics,
    // The working source represents a positive feasibility tolerance with exact widened sides.
    @InternalKlauseApi
    val usesFeasibilityEnvelope: Boolean = false,
) {
    /** Whether caller policy changed any part of the source interpretation. */
    val hasOverrides: Boolean get() = declared != effective

    /** Whether policy declares a positive feasibility tolerance. */
    val relaxesFeasibility: Boolean
        get() = effective.feasibilityTolerance?.isExact == false

    // A format that types its floats states integer and Boolean relations exactly, so its slack reaches only
    // relations over a real coordinate; an untyped decimal format reads every row within the slack.
    @InternalKlauseApi
    fun relaxesRows(realCoordinates: Int): Boolean =
        effective.feasibilityTolerance?.isExact == false && (effective.floats == null || realCoordinates > 0)
}

@InternalKlauseApi
fun requireMatchingSemantics(
    subject: String,
    previous: EffectiveSourceSemantics?,
    semantics: EffectiveSourceSemantics,
) = require(previous == null ||
    (previous.declared == semantics.declared && previous.effective == semantics.effective)
) { "$subject belongs to a different source interpretation" }

/** Immutable source declaration policy, independent of a strategy or execution projection. */
interface SourceSemanticsOwner {
    /** Effective policy retained unchanged for this source's lifetime. */
    val semantics: EffectiveSourceSemantics
}

@InternalKlauseApi
val defaultIrSemantics: EffectiveSourceSemantics = SourceSemantics(SourceFormat.IR).resolve()
