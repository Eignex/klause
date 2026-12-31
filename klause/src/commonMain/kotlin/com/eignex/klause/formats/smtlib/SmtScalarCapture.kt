package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

// Ties a lowered problem to the source [reduction] holds. The columns are named as the lowering spells them, its own
// among them.
internal fun SmtLibProblem.boundTo(
    reduction: SmtReduction,
    integers: Map<String, Int>,
    booleans: Map<String, Int>,
    reals: Map<String, Int>,
    cancellation: ExecutionControl,
): SmtLibProblem {
    fun declared(columns: Map<String, Int>, sort: SmtSort): Map<String, Int> {
        val names = reduction.constantNames(sort, cancellation)
        return columns.filterKeys { smtSymbol(it) in names }
    }
    return copy(
        sourceBindings = reduction.polymorphicModel?.bindings(reduction.bindings) ?: reduction.bindings,
        privateBindings = defaultSmtArithmeticInterpretations() + reduction.privateBindings,
        originalSource = reduction.original?.let { SmtSourceSnapshot(it, reduction.polymorphicModel) },
        sourceChecks = reduction.checks,
        intVarNames = declared(integers, SmtSort.Int),
        boolVarNames = declared(booleans, SmtSort.Bool),
        realVarNames = declared(reals, SmtSort.Real),
        encodingIntVarNames = integers,
        encodingBoolVarNames = booleans,
        encodingRealVarNames = reals,
    ).withSourceWitnessValidation()
}

private fun defaultSmtArithmeticInterpretations(): Map<String, SmtReconstruction> {
    val intDefault = SmtValue.Function(listOf(SmtSort.Int, SmtSort.Int), emptyList(), SmtValue.Integer("0"))
    val realDefault = SmtValue.Function(listOf(SmtSort.Real, SmtSort.Real), emptyList(), SmtValue.Real("0.0"))
    return mapOf(
        "@operation:div" to SmtReconstruction { intDefault },
        "@operation:mod" to SmtReconstruction { intDefault },
        "@operation:/" to SmtReconstruction { realDefault },
    )
}

internal fun SmtReduction.constantNames(sort: SmtSort, cancellation: ExecutionControl): Set<String> = buildSet {
    for (declaration in declarations) {
        cancellation.polynomialSourceCheckpoint()
        if (declaration.parameters.isEmpty() && declaration.result == sort) add(smtSymbol(declaration.name))
    }
}
