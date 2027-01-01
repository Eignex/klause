package com.eignex.klause.presolve.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.magnitudeBitLength

@InternalKlauseApi
class ExactEchelonOutcome(
    val inconsistent: Boolean,
    val dependentRows: IntArray = IntArray(0),
)

@InternalKlauseApi
fun interface ExactEqualityEchelon {
    fun eliminate(
        indices: List<IntArray>,
        values: List<Array<BigInt>>,
        cols: Int,
        rhs: Array<BigInt>,
        cancellation: ExecutionControl,
    ): ExactEchelonOutcome
}

internal fun bigIntWords(value: BigInt): Long {
    val bits = value.magnitudeBitLength()
    return if (bits <= Long.SIZE_BITS) 1L else ((bits - 1) / Long.SIZE_BITS + 1).toLong()
}
