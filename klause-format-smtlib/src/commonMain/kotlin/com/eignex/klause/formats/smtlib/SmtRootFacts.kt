package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.linear.add
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

// Root numeric equalities of a recorded scalar problem, used to settle constant power exponents.
internal class SmtRootFacts(
    private val session: SmtTermSession,
    recorder: ProblemRecorder,
    private val control: ExecutionControl,
) {
    private data class Form(val terms: Map<Int, BigFraction>, val constant: BigFraction)

    private val columnParents = MutableIntIntMap()
    private val columnValues = MutableIntObjectMap<BigFraction>()

    init {
        recorder.forEachRow { row, guard, relation, _ ->
            if (guard == Lit.NONE && relation == LinearOp.EQ) equateZero(formOf(row))
        }
    }

    fun numberOf(term: SmtTerm): BigFraction? {
        val linear = session.recordedForm(term)
        return formOf(linear.columns, linear.coefficients, linear.constant).takeIf { it.terms.isEmpty() }?.constant
    }

    private fun columnRoot(column: Int): Int {
        var root = column
        while (true) root = columnParents.getOrDefault(root, -1).takeIf { it >= 0 } ?: break
        if (root != column) columnParents.put(column, root)
        return root
    }

    private fun equateZero(form: Form) {
        control.polynomialSourceCheckpoint(1)
        val columns = form.terms.keys.toList()
        if (columns.size == 1) {
            columnValues.put(columns[0], (form.constant * form.terms.getValue(columns[0]).reciprocal()).negated())
            return
        }
        val isEquality = columns.size == 2 && form.constant.isZero &&
            form.terms.getValue(columns[0]) == form.terms.getValue(columns[1]).negated()
        if (isEquality) columnParents.put(columns[0], columns[1])
    }

    private fun formOf(row: ProblemRecorder.Row): Form = formOf(row.columns, row.coefficients, row.bound.negated())

    private fun formOf(columns: IntArray, coefficients: List<BigFraction>, constant: BigFraction): Form {
        val terms = HashMap<Int, BigFraction>()
        var sum = constant
        for ((index, column) in columns.withIndex()) {
            val root = columnRoot(column)
            val value = columnValues[root]
            if (value == null) terms.add(root, coefficients[index]) else sum += coefficients[index] * value
        }
        return Form(terms, sum)
    }
}
