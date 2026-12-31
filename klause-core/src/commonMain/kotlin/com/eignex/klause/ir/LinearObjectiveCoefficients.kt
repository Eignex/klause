package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/** Coefficients of a linear objective, indexed by variable id in each coordinate space. */
open class LinearObjectiveCoefficients @InternalKlauseApi constructor(
    /** Constant term, added to every value. */
    val constant: Long,
    @InternalKlauseApi
    val boolWeightValues: LongArray,
    @InternalKlauseApi
    val intCoefficientValues: LongArray,
    @InternalKlauseApi
    val realCoefficientValues: DoubleArray,
) {
    /** Independent copy of the boolWeights coordinates. */
    val boolWeights: LongArray get() = boolWeightValues.copyOf()

    /** Independent copy of the intCoefficients coordinates. */
    val intCoefficients: LongArray get() = intCoefficientValues.copyOf()

    /** Independent copy of the realCoefficients coordinates. */
    val realCoefficients: DoubleArray get() = realCoefficientValues.copyOf()

    /** Independent Boolean coefficients for destructuring. */
    operator fun component1(): LongArray = boolWeights

    /** Independent integer coefficients for destructuring. */
    operator fun component2(): LongArray = intCoefficients

    /** Constant term for destructuring. */
    operator fun component3(): Long = constant

    /** Independent real coefficients for destructuring. */
    operator fun component4(): DoubleArray = realCoefficients

    override fun toString(): String = "${this::class.simpleName}(boolWeights=${boolWeightValues.contentToString()}, " +
        "intCoefficients=${intCoefficientValues.contentToString()}, constant=$constant, " +
        "realCoefficients=${realCoefficientValues.contentToString()})"

    override fun equals(other: Any?): Boolean = other is LinearObjectiveCoefficients &&
        this::class == other::class && constant == other.constant &&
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
}
