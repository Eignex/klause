package com.eignex.klause.theory.qflra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.linear.ExactRowForm
import com.eignex.klause.ir.linear.ExactRowTermPool
import com.eignex.klause.ir.linear.exactForm
import com.eignex.klause.ir.linearRows
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.theory.rebindEncoding
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticExecution
import com.eignex.klause.util.work.PollStride
import com.eignex.util.numbers.minOf

@InternalKlauseApi
class PreparedExactLiraComponentFactory internal constructor(
    private val source: PreparedExactLiraSource,
) {
    fun withTrailingFactor(factor: Factor, stop: ExecutionControl): PreparedExactLiraComponentFactory? {
        if (stop()) return null
        val model = source.model
        val extended = model.rebindEncoding(model, model.factors + factor, null)
        return sharedExactLiraSource(extended, stop, prefix = source)?.let(::PreparedExactLiraComponentFactory)
    }

    fun open(
        modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)? = null,
    ): SourceLiraComponent = SourceLiraComponent(source, IntArray(0), modelContribution)

    fun open(
        finiteIntegerVariables: IntArray,
        modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)? = null,
    ): SourceLiraComponent = SourceLiraComponent(source, finiteIntegerVariables.copyOf(), modelContribution)
}

@InternalKlauseApi
fun prepareExactLiraSource(
    fragment: Problem,
    stop: ExecutionControl,
): PreparedExactLiraComponentFactory? = sharedExactLiraSource(fragment, stop)
    ?.let(::PreparedExactLiraComponentFactory)?.takeUnless { stop() }

internal class PreparedExactLiraSource(
    val model: Problem,
    val exactForms: List<List<ExactRowForm>>,
)

private fun sharedExactLiraSource(
    model: Problem,
    stop: ExecutionControl,
    prefix: PreparedExactLiraSource? = null,
): PreparedExactLiraSource? {
    val execution = ArithmeticExecution(stop) { throw LinearPreparationInterrupted() }
    return try {
        execution.operation { sharedExactLiraSourceWithin(model, stop, execution, prefix) }
    } catch (_: LinearPreparationInterrupted) {
        null
    }
}

private class LinearPreparationInterrupted : RuntimeException()

private fun sharedExactLiraSourceWithin(
    model: Problem,
    stop: ExecutionControl,
    execution: ArithmeticExecution,
    prefix: PreparedExactLiraSource?,
): PreparedExactLiraSource? {
    fun charge(units: Long) {
        var remaining = units
        while (remaining > 0L) {
            val count = minOf(remaining, Int.MAX_VALUE.toLong()).toInt()
            execution.advance(count) {}
            remaining -= count
        }
    }
    charge(1)
    val firstFactor = prefix?.model?.factors?.size ?: 0
    val newFactorCount = model.factors.size - firstFactor
    val exactForms = ArrayList<List<ExactRowForm>>(newFactorCount)
    val terms = ExactRowTermPool()
    val rows = PollStride(calls = 64)
    for (factorIndex in firstFactor until model.factors.size) {
        charge(1)
        val factor = model.factors[factorIndex]
        val form = factor.linearForm
        if (form !is LinearForm.Conjunction && form !is LinearForm.Disjunction) return null
        val factorRows = factor.linearRows
        val forms = if (factorRows.size > 1) ArrayList<ExactRowForm>(factorRows.size) else null
        var singleForm: ExactRowForm? = null
        for (row in factorRows) {
            charge(1)
            when (val constants = row.constants) {
                is IntegralConstants -> Unit
                is RealConstants -> {
                    if (!constants.bound.isFinite()) return null
                    for (index in 0 until constants.intCoefficients.sourceSize) {
                        charge(1)
                        if (!constants.intCoefficients.sourceAt(index).isFinite()) return null
                    }
                    for (index in 0 until constants.realCoefficients.sourceSize) {
                        charge(1)
                        if (!constants.realCoefficients.sourceAt(index).isFinite()) return null
                    }
                }
            }
            // Exact rational conversion and its owned term buffers are one atomic row operation.
            charge(4L * ((row.constants as? RealConstants)?.sourceSize ?: row.size) + 4L)
            charge(row.size.toLong() + 1L)
            val exact = row.exactForm(model.numRealVars, terms)
            if (rows.due() && stop()) return null
            if (forms != null) forms += exact else singleForm = exact
        }
        charge(factorRows.size.toLong() + 1L)
        exactForms += when {
            forms != null -> forms
            singleForm != null -> listOf(singleForm)
            else -> emptyList()
        }
    }
    charge(exactForms.size + 1L)
    if (prefix != null) charge(prefix.exactForms.size.toLong())
    return PreparedExactLiraSource(model, prefix?.let { it.exactForms + exactForms } ?: exactForms)
        .takeUnless { stop() }
}
