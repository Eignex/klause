package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyLongArray
import kotlin.jvm.JvmOverloads
import kotlin.jvm.JvmSynthetic

/** Immutable linear objective coefficients produced by lowering. */
class LinearObjectiveSpec private constructor(
    constant: Long,
    boolWeightValues: LongArray,
    intCoefficientValues: LongArray,
    realCoefficientValues: DoubleArray,
) : LinearObjectiveCoefficients(constant, boolWeightValues, intCoefficientValues, realCoefficientValues) {
    /** Capture coefficients indexed by variable id in each coordinate space. */
    @JvmOverloads
    constructor(
        boolWeights: LongArray = emptyLongArray(),
        intCoefficients: LongArray = emptyLongArray(),
        constant: Long = 0L,
        realCoefficients: DoubleArray = emptyDoubleArray(),
    ) : this(constant, boolWeights.copyOf(), intCoefficients.copyOf(), realCoefficients.copyOf())

    /** Copy this objective, capturing every replacement coefficient buffer. */
    fun copy(
        boolWeights: LongArray = boolWeightValues,
        intCoefficients: LongArray = intCoefficientValues,
        constant: Long = this.constant,
        realCoefficients: DoubleArray = realCoefficientValues,
    ): LinearObjectiveSpec = LinearObjectiveSpec(boolWeights, intCoefficients, constant, realCoefficients)

    @InternalKlauseApi
    companion object {
        // The builder transfers a finished buffer and never writes to it again.
        @JvmSynthetic
        fun takeBoolWeights(boolWeights: LongArray, constant: Long): LinearObjectiveSpec =
            LinearObjectiveSpec(constant, boolWeights, emptyLongArray(), emptyDoubleArray())
    }
}
