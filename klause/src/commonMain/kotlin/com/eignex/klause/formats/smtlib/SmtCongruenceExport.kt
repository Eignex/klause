package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtApplication
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap

// States for a recording session what its search would find by congruence: applications of one function to equal
// arguments have equal results. Applications whose arguments are equal in every model get equal results at once, and a
// pair with an argument that differs in every model needs no statement. A function over free sorts whose elements are
// listed by the script is a table instead: every application reads the cell its arguments select.
//
// It also has [SmtArrayExport] and [SmtDatatypeExport] state the theories of arrays and datatypes, and closes the free
// sorts. Values of one are told apart by an integer, and as many integers as the sort has terms are enough: the
// statements speak of terms only, those for the elements and indices of arrays and the fields of datatypes included,
// and an array or a datatype may hold a value of its own where no term stands for it.
internal class SmtCongruenceExport(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder,
    equality: (SmtTerm, SmtTerm) -> SmtTerm,
    choice: (SmtTerm, SmtTerm, SmtTerm) -> SmtTerm,
    private val control: ExecutionControl,
) {
    private class Application(source: SmtApplication) {
        val symbol = source.symbol.id
        val parameters = source.symbol.parameterSorts
        val arguments = source.arguments
        val result = source.result
        var values: List<Any> = emptyList()
        var resultValue: Any = Unit
    }

    // The applications of one function, whose arguments all range over the listed elements of their sorts. A cell has
    // an element at every position.
    private class Table(
        val applications: List<Application>,
        val elements: List<Map<Any, SmtTerm>>,
        val cells: Map<List<Any>, SmtTerm>,
    )

    private val facts = SmtRootFacts(session, recorder, control)
    private val equalities = SmtStatedEqualities(session, facts, equality)
    private val arrays = SmtArrayExport(session, facts, equalities, choice, control).also { equalities.arrays = it }
    private val datatypes = SmtDatatypeExport(session, recorder, facts, equalities, control).also {
        equalities.datatypes = it
    }

    // [constants] are the declared constants of free sorts. A choice between two terms adds no value to its sort.
    fun state(constants: List<SmtTerm>) {
        val applications = session.recordedApplications().map(::Application)
        val kept = mergeEqual(applications)
        datatypes.refuteCycles()
        if (session.isRootUnsat()) return
        facts.noteDifferences()
        arrays.stateSource()
        datatypes.stateSource()
        val functions = kept.groupBy { it.symbol }
        val tables = tables(kept, functions)
        for ((symbol, group) in functions) {
            if (session.isRootUnsat()) return
            val table = tables[symbol]
            if (table != null) stateLookups(table) else statePairs(group)
        }
        stateContents()
        if (session.isRootUnsat()) return
        val terms = constants + kept.map { it.result } + arrays.introduced + datatypes.introduced
        val bounds = identityBounds(terms)
        for ((sort, identities) in session.identityTerms) {
            for (term in identities) recorder.setBounds(columnOf(term), 0L, bounds.getValue(sort))
        }
    }

    // The facts once the numbers that follow from others are known and equal terms have equal applications, elements
    // and fields.
    fun closedFacts(): SmtRootFacts {
        facts.equateNumbers()
        mergeEqual(session.recordedApplications().map(::Application))
        facts.equateNumbers()
        return facts
    }

    // States the elements of arrays and the fields of datatypes, which can hold each other.
    private fun stateContents() {
        do {
            arrays.stateElements()
            val statedFields = datatypes.stateFields()
            val statedElements = arrays.stateCongruence()
        } while (!datatypes.isEmpty && (statedFields || statedElements) && !session.isRootUnsat())
        if (session.isRootUnsat()) return
        arrays.requireOpenIndices()
        datatypes.stateHeights()
        if (!session.isRootUnsat()) datatypes.stateNumbers()
    }

    // Gives applications with the same arguments the same result, which can make further arguments the same, and
    // answers one application of each kind.
    private fun mergeEqual(applications: List<Application>): List<Application> {
        val first = LinkedHashMap<Pair<Int, List<Any>>, Application>()
        do {
            var changed = arrays.mergeEqual()
            if (datatypes.mergeEqual()) changed = true
            if (facts.equateDivisions()) changed = true
            first.clear()
            for (application in applications) {
                step()
                application.values = application.arguments.map(facts::valueOf)
                val known = first.getOrPut(application.symbol to application.values) { application }
                if (known !== application && equalities.merge(known.result, application.result)) changed = true
            }
        } while (changed && !session.isRootUnsat())
        for (application in first.values) application.resultValue = facts.valueOf(application.result)
        return first.values.toList()
    }

    private fun identityBounds(terms: List<SmtTerm>): Map<SmtTermSort, Long> {
        val values = session.identityTerms.keys.associateWith { HashSet<Any>() }
        for (term in terms) {
            step()
            values[term.sort]?.add(facts.valueOf(term))
        }
        return values.mapValues { (_, distinct) -> maxOf(distinct.size, 1) - 1L }
    }

    // The integer column that holds the identity of a [term] of a free sort.
    private fun columnOf(term: SmtTerm): Int = Term.intVar(session.recordedForm(term).columns.single())

    private fun statePairs(applications: List<Application>) {
        val selections = SmtCongruentSelections(applications[0].arguments.size, facts, equalities, ::step)
        for (application in applications) {
            selections.add(SmtSelection(application.arguments, application.result, facts))
        }
    }

    // A table takes the place of the pairs of a function when it has no more cells than the function has applications,
    // when the script applies the function to every cell, and when every argument is known to be a listed element.
    private fun tables(applications: List<Application>, functions: Map<Int, List<Application>>): Map<Int, Table> {
        val elements = listedElements()
        if (elements.isEmpty()) return emptyMap()
        val tables = HashMap<Int, Table>()
        for ((symbol, group) in functions) tableOf(group, elements)?.let { tables[symbol] = it }
        if (tables.isEmpty()) return tables
        val listed = facts.listedValues(elements)
        // Its cells bound the results of a function when they all are listed elements.
        val bounded = tables.filterValues { table ->
            table.cells.values.all { cell -> facts.valueOf(cell) in listed }
        }.keys
        for (application in applications) {
            step()
            if (application.symbol !in tables) continue
            if (application.values.any { it !in listed }) tables.remove(application.symbol)
            else if (application.symbol in bounded) listed += application.resultValue
        }
        return tables
    }

    // The largest group of terms of each free sort that the script makes pairwise distinct.
    private fun listedElements(): Map<SmtTermSort, Map<Any, SmtTerm>> {
        val terms = MutableIntObjectMap<SmtTerm>()
        for (term in session.identityTerms.values.flatten()) terms.put(columnOf(term), term)
        val elements = HashMap<SmtTermSort, Map<Any, SmtTerm>>()
        for (columns in recorder.distinctGroups) {
            step()
            val group = columns.toList().mapNotNull { terms[Term.intVar(it)] }
            if (group.size < columns.size || columns.size <= (elements[group[0].sort]?.size ?: 0)) continue
            val values = group.associateBy(facts::valueOf)
            if (values.size == group.size) elements[group[0].sort] = values
        }
        return elements
    }

    private fun tableOf(group: List<Application>, listed: Map<SmtTermSort, Map<Any, SmtTerm>>): Table? {
        // A cell that is an array would take part in every comparison of the arrays it is looked up for.
        if (group[0].result.sort is SmtTermSort.Array) return null
        val elements = group[0].parameters.map { listed[it] ?: return null }
        var size = 1
        for (values in elements) {
            if (size > group.size / values.size) return null
            size *= values.size
        }
        val cells = HashMap<List<Any>, SmtTerm>()
        for (application in group) {
            step()
            val isCell = elements.indices.all { application.values[it] in elements[it] }
            if (isCell) cells[application.values] = application.result
        }
        return if (cells.size == size) Table(group, elements, cells) else null
    }

    // Selects one argument at a time, so that applications with the same last arguments share the lookup over those.
    private fun stateLookups(table: Table) {
        val results = HashMap(table.cells)
        val known = table.applications.associate { it.values to it.result }
        fun lookup(arguments: List<SmtTerm>, values: List<Any>): SmtTerm {
            step()
            results[values]?.let { return it }
            val position = values.indices.first { values[it] !in table.elements[it] }
            val result = known[values] ?: session.declareConst(".cell", table.applications[0].result.sort)
            results[values] = result
            for ((value, element) in table.elements[position]) {
                if (facts.differ(values[position], value)) continue
                val cell = lookup(arguments.with(position, element), values.with(position, value))
                val differs = session.not(equalities.equal(arguments[position], element))
                equalities.stateEqual(cell, result, listOf(differs))
            }
            return result
        }
        for (application in table.applications) lookup(application.arguments, application.values)
    }

    private fun <T> List<T>.with(position: Int, value: T): List<T> = toMutableList().also { it[position] = value }

    private fun step() = control.polynomialSourceCheckpoint(1)
}
