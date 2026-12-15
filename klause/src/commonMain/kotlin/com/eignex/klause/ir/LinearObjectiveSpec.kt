package com.eignex.klause.ir

import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyLongArray
import kotlin.jvm.JvmOverloads
import kotlin.jvm.JvmSynthetic

/** Immutable linear objective coefficients produced by lowering. */
class LinearObjectiveSpec private constructor(
    /** Constant term. */
    val constant: Long,
    internal val boolWeightValues: LongArray,
    internal val intCoefficientValues: LongArray,
    internal val realCoefficientValues: DoubleArray,
) {
    /** Capture coefficients indexed by variable id in each coordinate space. */
    @JvmOverloads
    constructor(
        boolWeights: LongArray = emptyLongArray(),
        intCoefficients: LongArray = emptyLongArray(),
        constant: Long = 0L,
        realCoefficients: DoubleArray = emptyDoubleArray(),
    ) : this(constant, boolWeights.copyOf(), intCoefficients.copyOf(), realCoefficients.copyOf())

    /** Independent copy of the boolWeights coordinates. */
    val boolWeights: LongArray get() = boolWeightValues.copyOf()

    /** Independent copy of the intCoefficients coordinates. */
    val intCoefficients: LongArray get() = intCoefficientValues.copyOf()

    /** Independent copy of the realCoefficients coordinates. */
    val realCoefficients: DoubleArray get() = realCoefficientValues.copyOf()

    /** Copy this objective, capturing every replacement coefficient buffer. */
    fun copy(
        boolWeights: LongArray = boolWeightValues,
        intCoefficients: LongArray = intCoefficientValues,
        constant: Long = this.constant,
        realCoefficients: DoubleArray = realCoefficientValues,
    ): LinearObjectiveSpec = LinearObjectiveSpec(boolWeights, intCoefficients, constant, realCoefficients)

    /** Independent Boolean coefficients for destructuring. */
    operator fun component1(): LongArray = boolWeights

    /** Independent integer coefficients for destructuring. */
    operator fun component2(): LongArray = intCoefficients

    /** Constant term for destructuring. */
    operator fun component3(): Long = constant

    /** Independent real coefficients for destructuring. */
    operator fun component4(): DoubleArray = realCoefficients

    override fun toString(): String = "LinearObjectiveSpec(boolWeights=${boolWeightValues.contentToString()}, " +
        "intCoefficients=${intCoefficientValues.contentToString()}, constant=$constant, " +
        "realCoefficients=${realCoefficientValues.contentToString()})"

    override fun equals(other: Any?): Boolean = other is LinearObjectiveSpec &&
        constant == other.constant &&
        boolWeightValues.contentEquals(other.boolWeightValues) &&
        intCoefficientValues.contentEquals(other.intCoefficientValues) &&
        realCoefficientValues.contentEquals(other.realCoefficientValues)

    override fun hashCode(): Int {
        var h = constant.hashCode()
        h = 31 * h + boolWeightValues.contentHashCode()
        h = 31 * h + intCoefficientValues.contentHashCode()
        h = 31 * h + realCoefficientValues.contentHashCode()
        return h
    }

    internal companion object {
        // The builder transfers a finished buffer and never writes to it again.
        @JvmSynthetic
        fun takeBoolWeights(boolWeights: LongArray, constant: Long): LinearObjectiveSpec =
            LinearObjectiveSpec(constant, boolWeights, emptyLongArray(), emptyDoubleArray())
    }
}
