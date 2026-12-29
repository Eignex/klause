package com.eignex.klause.formats.smtlib

// The truth of every assertion of a script that holds words, evaluated on the constants of a candidate apart from the
// encoding that found it.
internal class SmtAssertionTruths(
    commands: List<SExpr>,
    private val constants: List<Pair<SmtSourceDeclaration, SmtReconstruction>>,
) {
    private val context = commands.filter { it.headText !in setOf("assert", "minimize", "maximize") }
    private val formulas = commands.filter { it.headText == "assert" }.map { (it as SExpr.SList).items[1] }

    // Null stands for an assertion that the retained values or their exact arithmetic do not settle.
    fun on(values: SmtModelValues): Sequence<Boolean?> {
        val model = SmtSourceModel(constants.map { (declaration, recipe) -> declaration to recipe.reconstruct(values) })
        val evaluator = SmtFixedModel(context, model, values, values.cancellation, allowSolverSymbols = true)
        return formulas.asSequence().map { evaluator.truth(it) }
    }
}
