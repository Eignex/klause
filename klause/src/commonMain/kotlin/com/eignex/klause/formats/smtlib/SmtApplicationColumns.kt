package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.Term
import com.eignex.klause.theory.smt.SmtLinearForm
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

// An application of a function from numbers to a number, in a lowered problem: its arguments over the columns, and the
// column that holds its result.
internal class SmtApplicationColumns(val arguments: List<SmtLinearForm>, val result: Int)

// A recipe of a function that tells where the lowering put the applications of the script. It leaves out those that
// no such columns describe.
internal interface SmtFunctionReconstruction : SmtReconstruction {
    fun applications(problem: SmtLibProblem): List<SmtApplicationColumns>
}

internal val SmtSourceDeclaration.isNumeric: Boolean
    get() = (parameters + result).all { it == SmtSort.Int || it == SmtSort.Real }

// The applications of each declared function over numbers, by its name.
internal fun SmtLibProblem.applicationColumns(): Map<String, List<SmtApplicationColumns>> {
    val applications = HashMap<String, List<SmtApplicationColumns>>()
    for (binding in sourceBindings) {
        val recipe = binding.reconstruction as? SmtFunctionReconstruction ?: continue
        val declaration = binding.declaration
        if (declaration.isNumeric) applications[declaration.name] = recipe.applications(this)
    }
    return applications
}

// The integer or real column that the lowering named [name], or null when it has none.
internal fun SmtLibProblem.numberColumn(name: String): Int? =
    encodingIntVarNames[name]?.let(Term::ofIntVar) ?: encodingRealVarNames[name]?.let(Term::ofRealVar)

internal fun formOfColumn(column: Int): SmtLinearForm =
    SmtLinearForm(intArrayOf(column), listOf(BigFraction.ONE), BigFraction.ZERO)

// The numbers a point gives, to which results of functions are added.
internal class SmtNumericPoint(val ints: MutableMap<Int, BigInt>, val reals: MutableMap<Int, BigFraction>) {
    // Adds the result of every application whose arguments follow from the numbers known, those of inner applications
    // before the ones around them. [resultsOf] gives the results of one function by the arguments.
    fun addResults(
        applications: Map<String, List<SmtApplicationColumns>>,
        resultsOf: (String) -> Map<List<BigFraction>, BigFraction>,
    ) {
        val results = HashMap<String, Map<List<BigFraction>, BigFraction>>()
        var open = applications.flatMap { (function, columns) -> columns.map { function to it } }
        while (open.isNotEmpty()) {
            val (known, waiting) = open.partition { (_, columns) -> columns.arguments.all { covers(it) } }
            if (known.isEmpty()) return
            for ((function, columns) in known) {
                val arguments = columns.arguments.map { valueOf(it) }
                results.getOrPut(function) { resultsOf(function) }[arguments]?.let { put(columns.result, it) }
            }
            open = waiting
        }
    }

    private fun covers(form: SmtLinearForm): Boolean = form.columns.all { valueOf(it) != null }

    private fun valueOf(form: SmtLinearForm): BigFraction {
        var value = form.constant
        for ((index, column) in form.columns.withIndex()) {
            value += form.coefficients[index] * checkNotNull(valueOf(column))
        }
        return value
    }

    private fun valueOf(column: Int): BigFraction? =
        if (Term.isInt(column)) ints[Term.intVar(column)]?.let(BigFraction::ofInteger) else reals[Term.realVar(column)]

    private fun put(column: Int, value: BigFraction) {
        if (Term.isInt(column)) ints[Term.intVar(column)] = value.num else reals[Term.realVar(column)] = value
    }
}
