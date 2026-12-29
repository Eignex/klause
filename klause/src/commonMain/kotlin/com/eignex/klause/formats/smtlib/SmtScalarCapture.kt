package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

// A reduction owns both the declarations used for encoding and the checks that read them.
// Arithmetic reduction can add private coordinates even when the declared names stay identical.
internal class SmtScalarCapture(
    private val reduction: SmtReduction,
    private val cancellation: ExecutionControl,
) {
    private val spellings = HashMap<String, String>()
    val commands = reduction.commands.map { expression ->
        cancellation.polynomialSourceCheckpoint(1)
        val command = scalarCommand(expression)
        if (command is SmtScalarCommand.Declaration) {
            spellings[smtSymbol(command.spelling)] = command.spelling
        }
        command
    }

    val semanticDeclarations =
        reduction.constantNames(SmtSort.Int, cancellation) + reduction.constantNames(SmtSort.Real, cancellation)

    fun bind(source: SmtLibProblem): SmtLibProblem {
        cancellation.polynomialSourceCheckpoint()
        return source.boundTo(
            reduction,
            integers = restoreSpellings(source.intVarNames),
            booleans = restoreSpellings(source.boolVarNames),
            reals = restoreSpellings(source.realVarNames),
            cancellation = cancellation,
        )
    }

    private fun restoreSpellings(names: Map<String, Int>): Map<String, Int> = buildMap {
        for ((name, id) in names) {
            cancellation.polynomialSourceCheckpoint()
            put(spellings.getValue(smtSymbol(name)), id)
        }
    }
}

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

internal fun SmtReduction.constantNames(sort: SmtSort, cancellation: ExecutionControl): Set<String> = buildSet {
    for (declaration in declarations) {
        cancellation.polynomialSourceCheckpoint()
        if (declaration.parameters.isEmpty() && declaration.result == sort) add(smtSymbol(declaration.name))
    }
}
