package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.indices
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactRowForm
import com.eignex.klause.lp.ExactRowTermPool
import com.eignex.klause.lp.exactForm
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.theory.rebindEncoding
import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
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
    val arithmeticVariables: Set<Int>,
    val validated: Boolean,
)

internal fun legacyExactLiraSource(model: Problem): PreparedExactLiraSource {
    val terms = ExactRowTermPool()
    val exactForms = model.factors.map { factor -> factor.linearRows.map { it.exactForm(model.numRealVars, terms) } }
    val preparedRows = model.factors.flatMapIndexed { factorIndex, factor ->
        factor.linearRows.mapIndexed { index, row ->
            PreparedSourceRow(
                RowAddress(factorIndex, index),
                row,
                exactForms[factorIndex][index],
                row.booleanVariables().toIntArray(),
                factor.linearForm is LinearForm.Disjunction,
            )
        }
    }
    val arithmeticRows = model.factors.flatMap { it.linearRows }.filter { row ->
        (0 until row.size).any { !Term.isBool(row.ref(it)) }
    }
    val arithmeticVariables = arithmeticRows.flatMap { it.booleanVariables() }.toSet()
    return PreparedExactLiraSource(
        model, exactForms, preparedRows, arithmeticRows, arithmeticVariables, validated = false,
    )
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

private val noBooleanDependencies = IntArray(0)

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
    val exactForms = ArrayList<List<ExactRowForm>>()
    val terms = ExactRowTermPool()
    val preparedRows = ArrayList<PreparedSourceRow>()
    val arithmeticRows = ArrayList<LinearRow>()
    val arithmeticVariables = LinkedHashSet<Int>()
    val rows = PollStride(calls = 64)
    val firstFactor = prefix?.model?.factors?.size ?: 0
    for (factorIndex in firstFactor until model.factors.size) {
        charge(1)
        val factor = model.factors[factorIndex]
        val form = factor.linearForm
        if (form !is LinearForm.Conjunction && form !is LinearForm.Disjunction) return null
        val forms = ArrayList<ExactRowForm>()
        val sourceRows = form.rows
        for (rowIndex in sourceRows.indices) {
            charge(1)
            val row = sourceRows[rowIndex]
            when (val constants = row.constants) {
                is IntegralConstants -> Unit
                is RealConstants -> {
                    if (!constants.bound.isFinite()) return null
                    for (index in constants.intCoefficients.indices) {
                        charge(1)
                        if ( !constants.intCoefficients.at(index).isFinite()) return null
                    }
                    for (index in constants.realCoefficients.indices) {
                        charge(1)
                        if ( !constants.realCoefficients.at(index).isFinite()) return null
                    }
                }
            }
            val activator = row.activator
            var booleans: LinkedHashSet<Int>? = null
            var arithmetic = false
            for (index in 0 until row.size) {
                charge(1)
                val reference = row.ref(index)
                if (Term.isBool(reference)) {
                    val inputs = booleans ?: LinkedHashSet<Int>().also {
                        if (activator != LinearRow.ALWAYS) it.add(activator)
                        booleans = it
                    }
                    inputs.add(Lit.variable(Term.lit(reference)))
                } else {
                    arithmetic = true
                }
            }
            // Exact rational conversion and its owned term buffers are one atomic row operation.
            charge(4L * row.size + 4L)
            charge(row.size.toLong() + 1L)
            val exact = row.exactForm(model.numRealVars, terms)
            if (rows.due() && stop()) return null
            forms += exact
            val inputs = booleans?.toIntArray()
                ?: if (activator == LinearRow.ALWAYS) noBooleanDependencies else intArrayOf(activator)
            preparedRows += PreparedSourceRow(
                RowAddress(factorIndex, rowIndex), row, exact, inputs, form is LinearForm.Disjunction,
            )
            if (arithmetic) {
                arithmeticRows += row
                for (variable in inputs) {
                    charge(1)
                    arithmeticVariables += variable
                }
            }
        }
        charge(forms.size.toLong() + 1L)
        exactForms += forms
    }
    val publication = exactForms.size.toLong() + preparedRows.size + arithmeticRows.size + arithmeticVariables.size + 1L
    charge(publication)
    if (prefix != null) {
        // Existing row addresses are valid because the extension only appends factors.
        charge(prefix.exactForms.size.toLong() + prefix.preparedRows.size + prefix.arithmeticRows.size)
    }
    val variables = when {
        prefix == null -> arithmeticVariables.toSet()
        arithmeticVariables.isEmpty() -> prefix.arithmeticVariables
        else -> {
            charge(prefix.arithmeticVariables.size.toLong())
            prefix.arithmeticVariables + arithmeticVariables
        }
    }
    val source = PreparedExactLiraSource(
        model,
        prefix?.let { it.exactForms + exactForms } ?: exactForms,
        prefix?.let { it.preparedRows + preparedRows } ?: preparedRows,
        prefix?.let { it.arithmeticRows + arithmeticRows } ?: arithmeticRows,
        variables, validated = true,
    )
    return source.takeUnless { stop() }
}
