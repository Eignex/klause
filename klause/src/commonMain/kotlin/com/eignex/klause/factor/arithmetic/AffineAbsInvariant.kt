package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal class AffineAbsInvariant(factor: Abs) : RescoredInvariant() {
    private val affineOperand = checkNotNull(factor.affineOperand)
    private val affineResult = checkNotNull(factor.affineResult)
    private val branches = listOf(
        affineResult.comparedTo(affineOperand, BIG_ONE, LinearOp.EQ),
        affineResult.comparedTo(affineOperand, -BIG_ONE, LinearOp.EQ),
    )

    private fun residual(state: LocalSearchState, changed: Int, value: Long): BigInt {
        val at: (Int) -> Long = { variable ->
            if (variable == changed) value else state.assignment.intValue(variable)
        }
        return (affineOperand.evaluate(at).abs() - affineResult.evaluate(at)).abs()
    }

    override fun score(state: LocalSearchState, changed: Int, value: Long): Int {
        val residual = residual(state, changed, value)
        return compressViolation(if (residual.fitsLong()) residual.toLongExact() else Long.MAX_VALUE,
            state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val before = score(state)
        for (branch in branches) {
            val constants = branch.constants as IntegralConstants
            val variables = IntArray(branch.size) { Term.intVar(branch.ref(it)) }
            var activity = BIG_ZERO
            for (index in variables.indices) {
                activity += constants.exactCoeff(index) * bigIntOf(state.assignment.intValue(variables[index]))
            }
            for (index in variables.indices) {
                val variable = variables[index]
                val coefficient = constants.exactCoeff(index)
                val numerator = constants.exactBound - activity +
                    coefficient * bigIntOf(state.assignment.intValue(variable))
                for (target in listOf(floorDiv(numerator, coefficient), ceilDiv(numerator, coefficient)).distinct()) {
                    if (!target.fitsLong()) continue
                    val value = state.rootDomains[variable].clamp(target.toLongExact())
                    if (value != state.assignment.intValue(variable) && score(state, variable, value) <= before) {
                        sink.addChannelingIntSet(state, variable, value)
                    }
                }
            }
        }
    }
}
