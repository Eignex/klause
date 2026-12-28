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

    private val integerNames = declarations(SmtSort.Int)
    private val booleanNames = declarations(SmtSort.Bool)
    private val realNames = declarations(SmtSort.Real)
    val semanticDeclarations = integerNames + realNames

    private fun declarations(sort: SmtSort): Set<String> = buildSet {
        for (declaration in reduction.declarations) {
            cancellation.polynomialSourceCheckpoint()
            if (declaration.parameters.isEmpty() && declaration.result == sort) add(smtSymbol(declaration.name))
        }
    }

    fun bind(source: SmtLibProblem): SmtLibProblem {
        cancellation.polynomialSourceCheckpoint()
        val integers = restoreSpellings(source.intVarNames)
        val booleans = restoreSpellings(source.boolVarNames)
        val reals = restoreSpellings(source.realVarNames)
        return source.copy(
            sourceBindings = reduction.polymorphicModel?.bindings(reduction.bindings) ?: reduction.bindings,
            privateBindings = defaultSmtArithmeticInterpretations() + reduction.privateBindings,
            originalSource = reduction.original?.let { SmtSourceSnapshot(it, reduction.polymorphicModel) },
            sourceChecks = reduction.checks,
            intVarNames = integers.filterKeys { smtSymbol(it) in integerNames },
            boolVarNames = booleans.filterKeys { smtSymbol(it) in booleanNames },
            realVarNames = reals.filterKeys { smtSymbol(it) in realNames },
            encodingIntVarNames = integers,
            encodingBoolVarNames = booleans,
            encodingRealVarNames = reals,
        ).withSourceWitnessValidation()
    }

    private fun restoreSpellings(names: Map<String, Int>): Map<String, Int> = buildMap {
        for ((name, id) in names) {
            cancellation.polynomialSourceCheckpoint()
            put(spellings.getValue(smtSymbol(name)), id)
        }
    }
}
