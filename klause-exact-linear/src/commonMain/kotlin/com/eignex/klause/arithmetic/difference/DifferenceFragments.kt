package com.eignex.klause.arithmetic.difference

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.impliedLinearRows

// Whether integer difference constraints express the whole of [factor].
internal fun isDifferenceFactor(factor: Factor): Boolean {
    if (factor.intVars.isEmpty()) return true
    val rows = factor.impliedLinearRows
    return factor.linearForm is LinearForm.Conjunction && rows.isNotEmpty() && rows.all { it.isDifference() }
}

private fun LinearRow.isDifference(): Boolean {
    if (!isIntegerOnly || constants !is IntegerConstants || strict || size !in 1..2) return false
    val scale = coeff(0)
    if (scale == 0L || scale == Long.MIN_VALUE || (size == 2 && coeff(1) != -scale)) return false
    val always = activator == LinearRow.ALWAYS
    return when (relation) {
        LinearOp.LE -> always || bound != Long.MAX_VALUE
        LinearOp.GE -> bound != Long.MIN_VALUE
        LinearOp.EQ -> always && bound != Long.MIN_VALUE && bound % scale == 0L
        LinearOp.NE -> false
    }
}
