package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class TranscendentalDistinct(operands: List<TranscendentalExpression>) : TranscendentalFormula {
    private val values = operands.toTypedArray()
    val operands: List<TranscendentalExpression> get() = values.toList()
    private val hash = 31 * values.contentHashCode() + 7
    override fun hashCode(): Int = hash
    override fun equals(other: Any?): Boolean =
        this === other || (other is TranscendentalDistinct && hash == other.hash && values.contentEquals(other.values))
}
