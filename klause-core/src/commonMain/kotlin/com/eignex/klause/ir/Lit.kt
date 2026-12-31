package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/**
 * Literal encoding: `lit = (variable shl 1) or (if negated 1 else 0)`.
 * `lit xor 1` flips polarity, `lit ushr 1` recovers the variable.
 */
object Lit {
    /** A value no literal takes, standing for "no literal": every non-negative int encodes one, 0 included. */
    const val NONE: Int = -1

    @InternalKlauseApi
    const val MAX_VARIABLE: Int = Int.MAX_VALUE ushr 1

    @InternalKlauseApi
    const val MAX_BOOL_VARS: Int = MAX_VARIABLE + 1

    /** Encode a literal from its [variable] id and polarity ([positive] = non-negated). */
    fun make(variable: Int, positive: Boolean): Int = (variable shl 1) or if (positive) 0 else 1

    /** The variable id carried by [lit]. */
    fun variable(lit: Int): Int = lit ushr 1

    /** True iff [lit] is a positive (non-negated) literal. */
    fun isPositive(lit: Int): Boolean = (lit and 1) == 0

    /** The literal with flipped polarity. */
    fun negate(lit: Int): Int = lit xor 1

    /** Evaluate [lit] given its variable's [value]. */
    fun evaluate(lit: Int, value: Boolean): Boolean = value xor !isPositive(lit)

    // The distinct [literals] in order, or null when a literal and its negation are among them. Leaves the array as is.
    @InternalKlauseApi
    fun distinctOrNull(literals: IntArray): IntArray? {
        if (literals.size < 2) return literals
        val sorted = literals.sortedArray()
        var size = 1
        for (i in 1 until sorted.size) {
            val literal = sorted[i]
            val previous = sorted[size - 1]
            if (literal == previous) continue
            if (literal == negate(previous)) return null
            sorted[size++] = literal
        }
        return if (size == sorted.size) sorted else sorted.copyOf(size)
    }
}
