package com.eignex.klause.cli

import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.flatzinc.FlatZincProgram
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem

internal fun booleanElementPreparationDiagnostics(program: FlatZincProgram): (Problem, (String) -> Unit) -> Unit {
    val lookups = program.booleanElementLookups
    val entryColumns = HashSet<Int>()
    val resultColumns = HashSet<Int>()
    for (element in lookups) {
        resultColumns.add(element.result)
        if (element.arrIsVars) for (entry in element.arr) entryColumns.add(entry.toInt())
    }
    return { after, emit ->
        emit("  Boolean element lookup factors emitted: ${lookups.size}")
        emit("  Boolean variable element lookup factors emitted: ${lookups.count { it.arrIsVars }}")
        emit("  Boolean element entry occurrences: ${lookups.filter { it.arrIsVars }.sumOf { it.arr.size.toLong() }}")
        emit("  Boolean element entry columns emitted: ${entryColumns.size}")
        emit("  Boolean element result columns emitted: ${resultColumns.size}")
        emit("  Boolean element columns used as both entry and result: ${entryColumns.count { it in resultColumns }}")
        reportChannels("before", program.problem, entryColumns, resultColumns, emit)
        reportChannels("after", after, entryColumns, resultColumns, emit)
    }
}

private fun reportChannels(
    phase: String,
    problem: Problem,
    entryColumns: Set<Int>,
    resultColumns: Set<Int>,
    emit: (String) -> Unit,
) {
    var entryLinks = 0
    var resultLinks = 0
    var distinctLinks = 0
    val remainingEntries = HashSet<Int>()
    var remainingLookups = 0
    for (factor in problem.factors) {
        if (factor is Element) {
            if (factor.result in resultColumns) remainingLookups++
            if (factor.arrIsVars) for (entry in factor.arr) {
                val column = entry.toInt()
                if (column in entryColumns) remainingEntries.add(column)
            }
        } else if (factor is ReifiedLinear) {
            val column = factor.vars.singleOrNull() ?: continue
            val constants = factor.integerConstants ?: continue
            if (factor.op != LinearOp.EQ || constants.coeff(0) != 1L || constants.bound !in 0L..1L) continue
            if (column in entryColumns) entryLinks++
            if (column in resultColumns) resultLinks++
            if (column in entryColumns || column in resultColumns) distinctLinks++
        }
    }
    emit("  Boolean element $phase entry links: $entryLinks")
    emit("  Boolean element $phase result links: $resultLinks")
    emit("  Boolean element $phase distinct links: $distinctLinks")
    emit("  Boolean element $phase referenced entry columns: ${remainingEntries.size}")
    emit("  Boolean element $phase lookup factors: $remainingLookups")
    emit("  Boolean element $phase model factors: ${problem.numFactors}")
    emit("  Boolean element $phase model int columns: ${problem.numIntVars}")
    emit("  Boolean element $phase model bool columns: ${problem.numBoolVars}")
}
