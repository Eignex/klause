package com.eignex.klause.factor.bool.internals

import com.eignex.klause.factor.CoeffLookup
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp

// The open sides of a range that a one-sided comparison leaves.
internal const val PB_NO_LOWER = Long.MIN_VALUE
internal const val PB_NO_UPPER = Long.MAX_VALUE

internal fun PbOp.lower(bound: Long): Long = if (this == PbOp.LE) PB_NO_LOWER else bound

internal fun PbOp.upper(bound: Long): Long = if (this == PbOp.GE) PB_NO_UPPER else bound

internal fun buildParityByVar(boolVars: IntArray, literals: IntArray): CoeffLookup {
    val parities = IntArray(boolVars.size)
    for (i in boolVars.indices) {
        var n = 0
        for (lit in literals) if (Lit.variable(lit) == boolVars[i]) n++
        parities[i] = n and 1
    }
    return CoeffLookup.build(boolVars, parities)
}
