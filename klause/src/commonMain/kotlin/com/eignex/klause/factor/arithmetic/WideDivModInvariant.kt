package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.lowering.wideDivModRows
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class WideDivModInvariant(private val relation: DivMod) : RescoredInvariant() {
    private val wideDividend = checkNotNull(relation.wideDividend)
    private val wideQuotient = checkNotNull(relation.wideQuotient)
    private val wideRemainder = checkNotNull(relation.wideRemainder)
    private val constantDivisor = checkNotNull(relation.constantDivisor)
    private val identity = wideDivModRows(relation).first()

    override fun score(state: LocalSearchState, changed: Int, value: Long): Int {
        val at: (Int) -> Long = { if (it == changed) value else state.assignment.intValue(it) }
        val expected = integerDivMod(wideDividend.evaluate(at), constantDivisor, relation.convention)
            ?: return compressViolation(Long.MAX_VALUE, state.violationSoftCap)
        val error = (expected.first - wideQuotient.evaluate(at)).abs() +
            (expected.second - wideRemainder.evaluate(at)).abs()
        return compressViolation(if (error > bigIntOf(Long.MAX_VALUE)) Long.MAX_VALUE else error.toLongExact(),
            state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val current = score(state)
        if (current == 0) return
        val constants = checkNotNull(identity.integralConstants)
        var residual = BIG_ZERO - constants.exactBound
        for (i in identity.vars.indices) {
            residual += constants.exactCoeff(i) *
                bigIntOf(state.assignment.intValue(identity.vars[i]))
        }
        for (i in 0 until minOf(identity.vars.size, WIDE_DIV_MOD_MAX_REPAIRS)) {
            val coefficient = constants.exactCoeff(i)
            if (coefficient.isZero()) continue
            val target = bigIntOf(state.assignment.intValue(identity.vars[i])) - residual / coefficient
            if (!target.fitsLong()) continue
            val variable = identity.vars[i]
            val value = target.toLongExact()
            if (value in state.rootDomains[variable] && value != state.assignment.intValue(variable) &&
                score(state, variable, value) <= current) {
                sink.addChannelingIntSet(state, variable, value)
            }
        }
    }
}
