package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.TranscendentalExpression

internal fun TranscendentalExpression.supportsTranscendentalObjective(): Boolean {
    val pending = ArrayDeque<TranscendentalExpression>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        when (val expression = pending.removeLast()) {
            is TranscendentalExpression.Constant, is TranscendentalExpression.Variable -> Unit
            is TranscendentalExpression.Sum -> pending.addAll(expression.operands)
            is TranscendentalExpression.Product -> pending.addAll(expression.operands)
            is TranscendentalExpression.Power -> pending.addLast(expression.base)
            else -> return false
        }
    }
    return true
}
