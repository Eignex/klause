package com.eignex.klause.bench.lab

import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull

internal class PreparedBlockWitness(
    private val problem: BakedProblem,
    private val variableOf: IntArray,
    private val isBoolean: BooleanArray,
    private val token: ExecutionControl,
) {
    // Every reader of a proposed coordinate must lie in the block or read a root-fixed value.
    // Return the number of unfixed finite coordinates covered by this diagnostic.
    fun check(columns: IntArray, values: LongArray): Int? {
        token.charge(4L * columns.size)
        if (token() || problem.semantics.relaxesFeasibility || columns.size != values.size) return null
        val assigned = HashMap<Int, Long>(columns.size)
        var unfixed = 0
        for (index in columns.indices) {
            val column = columns[index]
            val variable = variableOf[column]
            if (isBoolean[column] || variable !in 0 until problem.numIntVars) return null
            val domain = problem.rootIntDomain(variable)
            if (values[index] !in domain || assigned.put(variable, values[index]) != null) return null
            if (domain.min != domain.max) unfixed++
        }
        fun value(variable: Int): Long? = assigned[variable] ?:
            problem.rootIntDomain(variable).let { it.min.takeIf { lower -> lower == it.max } }
        for (factor in problem.factors) {
            val variables = factor.intVars
            token.charge(2L * variables.size + 1L)
            if (token()) return null
            if (variables.none { it in assigned }) continue
            if (factor.boolVars.isNotEmpty() || factor.variables.reals.isNotEmpty() ||
                variables.any { value(it) == null } || factor::class.simpleName !in LINEAR_FACTORS
            ) return null
            val rows = (factor.linearForm as? LinearForm.Conjunction)?.rows ?: return null
            if (rows.any { !accepts(it, ::value) }) return null
        }
        return unfixed.takeUnless { token() }
    }

    private fun accepts(row: LinearRow, value: (Int) -> Long?): Boolean {
        token.charge(4L * row.size + 1L)
        if (token() || !row.isLongUnconditional || !row.isIntegerOnly) return false
        var activity = 0L
        for (index in 0 until row.size) {
            val coordinate = value(Term.intVar(row.ref(index))) ?: return false
            val term = mulExactOrNull(row.coeff(index), coordinate) ?: return false
            activity = addExactOrNull(activity, term) ?: return false
        }
        return when (row.relation) {
            LinearOp.LE -> activity <= row.bound
            LinearOp.GE -> activity >= row.bound
            LinearOp.EQ -> activity == row.bound
            LinearOp.NE -> activity != row.bound
        }
    }
}

private val LINEAR_FACTORS = setOf("Linear", "ExactLinear", "ExactLinearInterval")
