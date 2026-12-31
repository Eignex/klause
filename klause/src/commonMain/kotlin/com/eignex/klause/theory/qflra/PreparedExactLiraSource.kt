package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactRowForm
import com.eignex.klause.ir.ExactRowTermPool
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.exactForm
import com.eignex.klause.ir.linearRows
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.theory.rebindEncoding
import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus

internal class PreparedExactLiraComponentFactory(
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
    ): ExactLiraSearchComponent = ExactLiraSearchComponent(source, modelContribution)

    fun open(
        finiteIntegerVariables: IntArray,
        modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)? = null,
    ): ExactLiraSearchComponent = ExactLiraSearchComponent(source, modelContribution, finiteIntegerVariables.copyOf())
}

internal fun prepareExactLiraSource(
    fragment: Problem,
    stop: ExecutionControl,
): PreparedExactLiraComponentFactory? = sharedExactLiraSource(fragment, stop)
    ?.let(::PreparedExactLiraComponentFactory)?.takeUnless { stop() }

internal class PreparedExactLiraSource(
    val model: Problem,
    val exactForms: List<List<ExactRowForm>>,
    val preparedRows: List<PreparedSourceRow>,
    val arithmeticRows: List<LinearRow>,
    val arithmeticVariables: BooleanArray,
)

internal fun exactLiraSource(model: Problem): PreparedExactLiraSource {
    require(model.supportsExactLira() || model.supportsExactLra()) { "unsupported exact linear component" }
    return checkNotNull(sharedExactLiraSource(model, ExecutionControl.Never))
}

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

private val EMPTY_INT_ARRAY = IntArray(0)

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
    val preparedRows = ArrayList<PreparedSourceRow>(newFactorCount)
    val arithmeticRows = ArrayList<LinearRow>()
    val arithmeticVariables = if (prefix == null) {
        BooleanArray(model.numBoolVars)
    } else {
        charge(prefix.arithmeticVariables.size.toLong())
        prefix.arithmeticVariables.copyOf(model.numBoolVars)
    }
    val rowBooleans = IntArrayList()
    val seen = GenerationMarks(model.numBoolVars)
    val rows = PollStride(calls = 64)
    for (factorIndex in firstFactor until model.factors.size) {
        charge(1)
        val factor = model.factors[factorIndex]
        val form = factor.linearForm
        if (form !is LinearForm.Conjunction && form !is LinearForm.Disjunction) return null
        val factorRows = factor.linearRows
        val forms = if (factorRows.size > 1) ArrayList<ExactRowForm>(factorRows.size) else null
        var singleForm: ExactRowForm? = null
        for ((rowIndex, row) in factorRows.withIndex()) {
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
            rowBooleans.clear()
            seen.clear()
            if (row.activator != LinearRow.ALWAYS) {
                seen.add(row.activator)
                rowBooleans.add(row.activator)
            }
            var arithmetic = false
            for (index in 0 until row.size) {
                charge(1)
                val reference = row.ref(index)
                if (Term.isBool(reference)) {
                    val variable = Lit.variable(Term.lit(reference))
                    if (seen.add(variable)) rowBooleans.add(variable)
                } else {
                    arithmetic = true
                }
            }
            // Exact rational conversion and its owned term buffers are one atomic row operation.
            charge(4L * ((row.constants as? RealConstants)?.sourceSize ?: row.size) + 4L)
            charge(row.size.toLong() + 1L)
            val exact = row.exactForm(model.numRealVars, terms)
            if (rows.due() && stop()) return null
            if (forms != null) forms += exact else singleForm = exact
            val booleans = if (rowBooleans.isEmpty()) EMPTY_INT_ARRAY else rowBooleans.toIntArray()
            preparedRows += PreparedSourceRow(
                RowAddress(factorIndex, rowIndex), row, exact, booleans, form is LinearForm.Disjunction,
            )
            if (arithmetic) {
                arithmeticRows += row
                for (variable in booleans) {
                    charge(1)
                    if (variable in arithmeticVariables.indices) arithmeticVariables[variable] = true
                }
            }
        }
        charge(factorRows.size.toLong() + 1L)
        exactForms += when {
            forms != null -> forms
            singleForm != null -> listOf(singleForm)
            else -> emptyList()
        }
    }
    val copies = exactForms.size.toLong() + preparedRows.size + arithmeticRows.size + 1L
    charge(copies)
    if (prefix != null) {
        // Existing row addresses are valid because the extension only appends factors.
        charge(prefix.exactForms.size.toLong() + prefix.preparedRows.size + prefix.arithmeticRows.size)
    }
    val source = PreparedExactLiraSource(
        model,
        prefix?.let { it.exactForms + exactForms } ?: exactForms,
        prefix?.let { it.preparedRows + preparedRows } ?: preparedRows,
        prefix?.let { it.arithmeticRows + arithmeticRows } ?: arithmeticRows,
        arithmeticVariables,
    )
    return source.takeUnless { stop() }
}
