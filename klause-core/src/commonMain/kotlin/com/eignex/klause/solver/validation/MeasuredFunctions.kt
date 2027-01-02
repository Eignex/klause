package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.util.numeric.MeasuredReal

// The value of a function at measured arguments, or null outside its domain. The table gives the domain and an outward
// enclosure; functions that grow without bound are measured in pairs, since their enclosure outgrows any fixed slack.
@InternalKlauseApi
fun measuredFunction(
    operator: NonlinearOperator,
    arguments: List<MeasuredReal>,
    step: () -> Unit,
): MeasuredReal? {
    if (arguments.any { !it.isDecided }) return MeasuredReal.UNDECIDED
    val boxes = arguments.map { RealBox(it.lower, it.upper) }
    val image = NonlinearFunctionTable.forwardNumerical(operator, boxes, step)
    if (image.isEmpty) return null
    val enclosed = MeasuredReal.within(image.lower, image.upper)
    if (enclosed.error == 0.0) return enclosed
    val measured = pairFunction(operator, arguments)
    return if (measured == null || !measured.isDecided || measured.error > enclosed.error) enclosed else measured
}

private fun pairFunction(operator: NonlinearOperator, arguments: List<MeasuredReal>): MeasuredReal? {
    val argument = arguments[0]
    return when (operator) {
        NonlinearOperator.Exp -> argument.exponential()
        is NonlinearOperator.ExpBase -> (MeasuredReal.of(operator.base).logarithm() * argument).exponential()
        NonlinearOperator.Log -> argument.logarithm()
        is NonlinearOperator.LogBase ->
            argument.logarithm() * MeasuredReal.of(operator.base).logarithm().reciprocal()
        is NonlinearOperator.RationalPower ->
            (argument.logarithm() * MeasuredReal.of(operator.exponent)).exponential()
        NonlinearOperator.VariablePower -> (argument.logarithm() * arguments[1]).exponential()
        NonlinearOperator.Sinh -> (argument.exponential() - (-argument).exponential()) * HALF
        NonlinearOperator.Cosh -> (argument.exponential() + (-argument).exponential()) * HALF
        else -> null
    }
}

private val HALF = MeasuredReal.exact(0.5)
