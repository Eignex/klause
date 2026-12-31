package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/** Relational operator for a linear constraint. */
enum class LinearOp {
    /** `≤`. */
    LE,

    /** `=`. */
    EQ,

    /** `≥`. */
    GE,

    /** `≠`. */
    NE,
    ;

    @InternalKlauseApi
    fun holds(order: Int, strict: Boolean = false): Boolean = when (this) {
        LE -> if (strict) order < 0 else order <= 0
        GE -> if (strict) order > 0 else order >= 0
        EQ -> order == 0
        NE -> order != 0
    }

    @InternalKlauseApi
    fun holds(value: Long, bound: Long): Boolean = holds(value.compareTo(bound))

    // Changing signs on both sides preserves equality and disequality.
    @InternalKlauseApi
    fun mirrored(): LinearOp = when (this) {
        LE -> GE
        GE -> LE
        EQ, NE -> this
    }
}
