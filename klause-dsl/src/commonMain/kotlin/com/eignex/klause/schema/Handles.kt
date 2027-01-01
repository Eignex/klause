package com.eignex.klause.schema

import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolTerm
import com.eignex.klause.model.FloatLinearConstraint
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntTerm
import com.eignex.klause.model.NominalEq
import com.eignex.util.numbers.BigFraction

/** DSL handle for a declared Boolean variable; usable directly as a [BoolTerm]. */
class BoolHandle(
    /** Name of the underlying Boolean variable. */
    val name: String,
) : BoolTerm {
    override fun toExpr(): BoolExpr = BoolRef(name, negated = false)
}

/** DSL handle for a declared nominal variable, exposing label equality tests. */
class NominalHandle(
    /** Name of the underlying nominal variable. */
    val name: String,
    /** The valid category labels. */
    val labels: List<String>,
) {
    /** `this == label`; the label must be one of [labels]. */
    infix fun eq(label: String): BoolExpr {
        require(label in labels) { "Label '$label' not in nominal '$name' (have $labels)" }
        return NominalEq(name, label)
    }

    /** `this != label`. */
    infix fun ne(label: String): BoolExpr = !eq(label)
}

/** DSL handle for a declared integer variable; usable directly as an [IntTerm]. */
class IntHandle(
    /** Name of the underlying integer variable. */
    val name: String,
    /** Inclusive lower bound of the domain; [Long.MIN_VALUE] when open below. */
    val min: Long,
    /** Inclusive upper bound of the domain; [Long.MAX_VALUE] when open above. */
    val max: Long,
) : IntTerm {
    override fun toIntExpr(): IntExpr = IntRef(name)
}

/**
 * Anything usable as a real-valued term in the float DSL — a [FloatHandle] or a (possibly
 * multi-term) [FloatExpr]. The arithmetic and comparison operators below are defined once over
 * `FloatTerm`, so handles, expressions, and `Double` constants all combine uniformly (mirroring
 * [com.eignex.klause.model.IntTerm]).
 */
interface FloatTerm {
    /** Coerce to the canonical linear [FloatExpr] form. */
    fun toFloatExpr(): FloatExpr
}

/**
 * DSL handle for a declared float variable. Combines and compares via the shared [FloatTerm]
 * operators, lowering to a [FloatLinearConstraint] AST node that the compiler turns into a linear
 * factor. Bucketing lives on the variable's spec, not on this handle.
 */
class FloatHandle(
    /** Name of the underlying float variable. */
    val name: String,
    /** Inclusive lower real bound. */
    val min: Double,
    /** Inclusive upper real bound. */
    val max: Double,
) : FloatTerm {
    override fun toFloatExpr(): FloatExpr = FloatExpr(this, coeff = BigFraction.ONE, offset = BigFraction.ZERO)
}

/**
 * Linear expression `Σ c_i · h_i + offset` over [FloatHandle]s in exact rational space. Build it with
 * the [FloatTerm] operators; comparisons lower to a [FloatLinearConstraint] AST node.
 */
class FloatExpr internal constructor(
    internal val terms: Map<FloatHandle, BigFraction>,
    internal val offset: BigFraction,
) : FloatTerm {

    internal constructor(handle: FloatHandle, coeff: BigFraction, offset: BigFraction) :
        this(if (coeff.isZero) emptyMap() else mapOf(handle to coeff), offset)

    override fun toFloatExpr(): FloatExpr = this

    internal fun shifted(d: Double): FloatExpr = FloatExpr(terms, offset + exactDouble(d, "float offset"))

    internal fun scaled(c: Double): FloatExpr = scaled(exactDouble(c, "float coefficient"))

    internal fun scaled(factor: BigFraction): FloatExpr {
        if (factor.isZero) return FloatExpr(emptyMap(), BigFraction.ZERO)
        return FloatExpr(terms.mapValues { it.value * factor }, offset * factor)
    }

    internal fun mergedWith(other: FloatExpr): FloatExpr {
        val merged = LinkedHashMap<FloatHandle, BigFraction>(terms)
        for ((h, c) in other.terms) {
            val sum = (merged[h] ?: BigFraction.ZERO) + c
            if (sum.isZero) merged.remove(h) else merged[h] = sum
        }
        return FloatExpr(merged, offset + other.offset)
    }

    internal fun compareWith(threshold: Double, op: IntCmpOp): BoolExpr {
        val bound = exactDouble(threshold, "float threshold")
        if (terms.isEmpty()) return constantBool(evalConstant(op, bound))
        val exactCoeffs = ArrayList<BigFraction>(terms.size)
        val coeffs = DoubleArray(terms.size)
        val names = ArrayList<String>(terms.size)
        var needsExactCoeffs = false
        for ((i, e) in terms.entries.withIndex()) {
            exactCoeffs.add(e.value)
            val approx = e.value.toDouble()
            val exact = approx.isFinite() && BigFraction.ofDouble(approx) == e.value
            coeffs[i] = if (approx.isFinite()) approx else 0.0
            if (!exact) needsExactCoeffs = true
            names.add(e.key.name)
        }
        val exactRhs = bound - offset
        val approxRhs = exactRhs.toDouble()
        val exactBound = approxRhs.isFinite() && BigFraction.ofDouble(approxRhs) == exactRhs
        return FloatLinearConstraint(
            coeffs = coeffs,
            varNames = names,
            op = op,
            bound = if (approxRhs.isFinite()) approxRhs else 0.0,
            exactCoeffs = if (needsExactCoeffs) exactCoeffs else null,
            exactBound = if (exactBound) null else exactRhs,
        )
    }

    private fun evalConstant(op: IntCmpOp, threshold: BigFraction): Boolean = when (op) {
        IntCmpOp.LE -> offset <= threshold
        IntCmpOp.LT -> offset < threshold
        IntCmpOp.GE -> offset >= threshold
        IntCmpOp.GT -> offset > threshold
        IntCmpOp.EQ -> offset == threshold
        IntCmpOp.NE -> offset != threshold
    }

    // The compiler's affine pass folds these.
    private fun constantBool(value: Boolean): BoolExpr = if (value) {
        IntCompare(IntLit(0), IntCmpOp.EQ, IntLit(0))
    } else {
        IntCompare(IntLit(0), IntCmpOp.NE, IntLit(0))
    }
}

private fun exactDouble(value: Double, role: String): BigFraction =
    requireNotNull(BigFraction.ofDouble(value)) { "$role must be finite, got $value" }

/** `this + other`. */
operator fun FloatTerm.plus(other: FloatTerm): FloatExpr = toFloatExpr().mergedWith(other.toFloatExpr())

/** `this + d`. */
operator fun FloatTerm.plus(d: Double): FloatExpr = toFloatExpr().shifted(d)

/** `d + this`. */
operator fun Double.plus(t: FloatTerm): FloatExpr = t + this

/** `this - other`. */
operator fun FloatTerm.minus(other: FloatTerm): FloatExpr = this + (-other)

/** `this - d`. */
operator fun FloatTerm.minus(d: Double): FloatExpr = toFloatExpr().shifted(-d)

/** `d - this`. */
operator fun Double.minus(t: FloatTerm): FloatExpr = (-t) + this

/** `c · this`. */
operator fun FloatTerm.times(c: Double): FloatExpr = toFloatExpr().scaled(c)

/** `c · this`. */
operator fun FloatTerm.times(c: Int): FloatExpr = toFloatExpr().scaled(BigFraction.ofLong(c.toLong()))

/** `c · this`. */
operator fun Double.times(t: FloatTerm): FloatExpr = t * this

/** `c · this`. */
operator fun Int.times(t: FloatTerm): FloatExpr = t * this

/** `-this`. */
operator fun FloatTerm.unaryMinus(): FloatExpr = toFloatExpr().scaled(BigFraction.MINUS_ONE)

/** `this ≤ threshold`. */
infix fun FloatTerm.le(threshold: Double): BoolExpr = toFloatExpr().compareWith(threshold, IntCmpOp.LE)

/** `this < threshold`. */
infix fun FloatTerm.lt(threshold: Double): BoolExpr = toFloatExpr().compareWith(threshold, IntCmpOp.LT)

/** `this ≥ threshold`. */
infix fun FloatTerm.ge(threshold: Double): BoolExpr = toFloatExpr().compareWith(threshold, IntCmpOp.GE)

/** `this > threshold`. */
infix fun FloatTerm.gt(threshold: Double): BoolExpr = toFloatExpr().compareWith(threshold, IntCmpOp.GT)

/** `this = threshold`. */
infix fun FloatTerm.eq(threshold: Double): BoolExpr = toFloatExpr().compareWith(threshold, IntCmpOp.EQ)

/** `this ≠ threshold`. */
infix fun FloatTerm.ne(threshold: Double): BoolExpr = toFloatExpr().compareWith(threshold, IntCmpOp.NE)

/** `this ≤ t`. */
infix fun Double.le(t: FloatTerm): BoolExpr = t.toFloatExpr().compareWith(this, IntCmpOp.GE)

/** `this < t`. */
infix fun Double.lt(t: FloatTerm): BoolExpr = t.toFloatExpr().compareWith(this, IntCmpOp.GT)

/** `this ≥ t`. */
infix fun Double.ge(t: FloatTerm): BoolExpr = t.toFloatExpr().compareWith(this, IntCmpOp.LE)

/** `this > t`. */
infix fun Double.gt(t: FloatTerm): BoolExpr = t.toFloatExpr().compareWith(this, IntCmpOp.LT)

/** `this = t`. */
infix fun Double.eq(t: FloatTerm): BoolExpr = t.toFloatExpr().compareWith(this, IntCmpOp.EQ)

/** `this ≠ t`. */
infix fun Double.ne(t: FloatTerm): BoolExpr = t.toFloatExpr().compareWith(this, IntCmpOp.NE)

/** `this ≤ other`. */
infix fun FloatTerm.le(other: FloatTerm): BoolExpr = (this - other) le 0.0

/** `this < other`. */
infix fun FloatTerm.lt(other: FloatTerm): BoolExpr = (this - other) lt 0.0

/** `this ≥ other`. */
infix fun FloatTerm.ge(other: FloatTerm): BoolExpr = (this - other) ge 0.0

/** `this > other`. */
infix fun FloatTerm.gt(other: FloatTerm): BoolExpr = (this - other) gt 0.0

/** `this = other`. */
infix fun FloatTerm.eq(other: FloatTerm): BoolExpr = (this - other) eq 0.0

/** `this ≠ other`. */
infix fun FloatTerm.ne(other: FloatTerm): BoolExpr = (this - other) ne 0.0
