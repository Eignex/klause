package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtApplication
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

// States for a recording session what its search would find by congruence: applications of one function to equal
// arguments have equal results. Applications whose arguments are equal in every model get equal results at once, and a
// pair with an argument that differs in every model needs no statement. A function over free sorts whose elements are
// listed by the script is a table instead: every application reads the cell its arguments select.
//
// It also closes the free sorts. Values of one are told apart by an integer, and as many integers as the sort has terms
// are enough, since a model needs no value that no term has.
internal class SmtCongruenceExport(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder,
    private val equality: (SmtTerm, SmtTerm) -> SmtTerm,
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
    private val equalities = HashMap<Pair<Any, Any>, SmtTerm>()

    // [constants] are the declared constants of free sorts. A choice between two terms adds no value to its sort.
    fun state(constants: List<SmtTerm>) {
        val applications = session.recordedApplications().map(::Application)
        val kept = mergeEqual(applications)
        if (session.isRootUnsat()) return
        facts.noteDifferences()
        val bounds = identityBounds(constants + kept.map { it.result })
        val functions = kept.groupBy { it.symbol }
        val tables = tables(kept, functions)
        for ((symbol, group) in functions) {
            if (session.isRootUnsat()) return
            val table = tables[symbol]
            if (table != null) stateLookups(table) else statePairs(group)
        }
        for ((sort, terms) in session.identityTerms) {
            for (term in terms) recorder.setUpperBound(columnOf(term), bounds.getValue(sort))
        }
    }

    // Gives applications with the same arguments the same result, which can make further arguments the same, and
    // answers one application of each kind.
    private fun mergeEqual(applications: List<Application>): List<Application> {
        val first = LinkedHashMap<Pair<Int, List<Any>>, Application>()
        do {
            var changed = false
            first.clear()
            for (application in applications) {
                step()
                application.values = application.arguments.map(facts::valueOf)
                val known = first.getOrPut(application.symbol to application.values) { application }
                if (known === application || facts.valueOf(known.result) == facts.valueOf(application.result)) continue
                stateEqual(known.result, application.result, emptyList())
                facts.equate(known.result, application.result)
                if (facts.valueOf(known.result) == facts.valueOf(application.result)) changed = true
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

    // An application is compared at the position whose constant leaves it the fewest candidates: those with the same
    // constant there and those with none.
    private fun statePairs(applications: List<Application>) {
        val arity = applications[0].arguments.size
        val byConstant = List(arity) { HashMap<Any, MutableList<Application>>() }
        val open = List(arity) { ArrayList<Application>() }
        val earlier = ArrayList<Application>()
        for (application in applications) {
            var candidates = listOf<List<Application>>(earlier)
            for (position in 0 until arity) {
                step()
                val value = application.values[position]
                if (!facts.isConstant(value)) continue
                val narrowed = listOf(byConstant[position][value].orEmpty(), open[position])
                if (narrowed.sumOf { it.size } < candidates.sumOf { it.size }) candidates = narrowed
            }
            for (group in candidates) for (candidate in group) statePair(candidate, application)
            earlier += application
            for (position in 0 until arity) {
                val value = application.values[position]
                val group = if (facts.isConstant(value)) byConstant[position].getOrPut(value) { ArrayList() }
                else open[position]
                group += application
            }
        }
    }

    private fun statePair(left: Application, right: Application) {
        step()
        if (left.resultValue == right.resultValue) return
        val open = left.arguments.indices.filter { left.values[it] != right.values[it] }
        if (open.any { facts.differ(left.values[it], right.values[it]) }) return
        stateEqual(left.result, right.result, open.map { difference(left.arguments[it], right.arguments[it]) })
    }

    private fun difference(left: SmtTerm, right: SmtTerm): SmtTerm {
        val key = facts.valueOf(left) to facts.valueOf(right)
        val equal = equalities[key] ?: equalities[key.second to key.first] ?: equality(left, right)
        equalities[key] = equal
        return session.not(equal)
    }

    // States that two terms are equal unless one of [alternatives] holds.
    private fun stateEqual(left: SmtTerm, right: SmtTerm, alternatives: List<SmtTerm>) {
        when (left.sort) {
            SmtTermSort.Bool -> {
                session.assertRootClause(alternatives + listOf(session.not(left), right))
                session.assertRootClause(alternatives + listOf(left, session.not(right)))
            }

            is SmtTermSort.BitVector ->
                if (alternatives.isEmpty()) session.assertRootBitVectorEqual(left, right)
                else session.assertRootBitVectorEqualUnless(alternatives, left, right)

            else ->
                if (alternatives.isEmpty()) session.assertPermanentLinearRelation(left, LinearOp.EQ, right)
                else session.assertRootClause(alternatives + session.eq(left, right))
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
                stateEqual(cell, result, listOf(difference(arguments[position], element)))
            }
            return result
        }
        for (application in table.applications) lookup(application.arguments, application.values)
    }

    private fun <T> List<T>.with(position: Int, value: T): List<T> = toMutableList().also { it[position] = value }

    private fun step() = control.polynomialSourceCheckpoint(1)
}

// What the recorded statements say about the values of terms in every model. The value of a term is a key that equal
// terms share: the literals of a Boolean or a word, and the linear form of any other term.
private class SmtRootFacts(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder,
    private val control: ExecutionControl,
) {
    private data class Form(val terms: Map<Int, BigFraction>, val constant: BigFraction)

    // The literal a variable equals, and the column a column equals, up to a root that has no entry.
    private val literalParents = MutableIntIntMap()
    private val columnParents = MutableIntIntMap()
    private val columnValues = MutableIntObjectMap<BigFraction>()

    // Forms that are nowhere zero, words that differ, and the distinct groups of each column.
    private val nonzero = HashSet<Form>()
    private val differentWords = HashSet<Pair<Any, Any>>()
    private val groups = HashMap<Any, MutableList<Int>>()

    init {
        recorder.forEachEqualLiterals(::equateLiterals)
        recorder.forEachRow { row, guard, relation, _ ->
            if (guard == Lit.NONE && relation == LinearOp.EQ) equateZero(formOf(row))
        }
    }

    fun valueOf(term: SmtTerm): Any = when (term.sort) {
        SmtTermSort.Bool -> listOf(rootOf(session.boolLiteralOf(term)))
        is SmtTermSort.BitVector -> wordOf(session.bvLiterals(term))
        else -> session.recordedForm(term).let { formOf(it.columns, it.coefficients, it.constant) }
    }

    fun isConstant(value: Any): Boolean =
        if (value is Form) value.terms.isEmpty()
        else (value as List<*>).all { it == session.trueLiteral || it == session.falseLiteral }

    fun equate(left: SmtTerm, right: SmtTerm) {
        val first = valueOf(left)
        val second = valueOf(right)
        if (first is Form) {
            equateZero(subtract(first, second as Form))
        } else {
            val literals = second as List<*>
            for ((index, literal) in (first as List<*>).withIndex()) {
                equateLiterals(literal as Int, literals[index] as Int)
            }
        }
    }

    // Reads the statements that keep two terms apart. The equalities have to be known by then.
    fun noteDifferences() {
        recorder.forEachRow { row, guard, relation, strict ->
            if (guard == Lit.NONE && (relation == LinearOp.NE || strict)) nonzero += scaled(formOf(row))
        }
        session.forEachComparedWords { left, right, equal ->
            val isRefuted = session.resolveRootLiteral(equal) == session.falseLiteral
            if (isRefuted) differentWords += wordOf(left) to wordOf(right)
        }
        for ((group, columns) in recorder.distinctGroups.withIndex()) {
            for (column in columns) {
                control.polynomialSourceCheckpoint(1)
                groups.getOrPut(columnForm(column)) { ArrayList() } += group
            }
        }
    }

    // Whether two values of one sort differ in every model.
    fun differ(left: Any, right: Any): Boolean {
        if (left is Form) {
            val difference = subtract(left, right as Form)
            if (difference.terms.isEmpty()) return !difference.constant.isZero
            return scaled(difference) in nonzero || groups[left].orEmpty().any { it in groups[right].orEmpty() }
        }
        val literals = right as List<*>
        return (left as List<*>).indices.any { left[it] == Lit.negate(literals[it] as Int) } ||
            left to right in differentWords || right to left in differentWords
    }

    // The values that are one of [elements] in every model: those, and any that a clause compares with nothing else.
    fun listedValues(elements: Map<SmtTermSort, Map<Any, SmtTerm>>): MutableSet<Any> {
        val listed = elements.values.flatMapTo(HashSet<Any>()) { it.keys }
        val comparisons = MutableIntObjectMap<Pair<Any, Any>>()
        recorder.forEachRow { row, guard, relation, _ ->
            val isComparison = guard != Lit.NONE && relation == LinearOp.EQ && row.columns.size == 2 &&
                row.bound.isZero && row.coefficients[0] == row.coefficients[1].negated()
            if (isComparison) comparisons.put(guard, columnForm(row.columns[0]) to columnForm(row.columns[1]))
        }
        val ofElements = HashSet(listed)
        recorder.forEachClause { clause ->
            val first = comparisons[clause[0]] ?: return@forEachClause
            for (value in listOf(first.first, first.second)) {
                val chosen = clause.all { literal ->
                    val sides = comparisons[literal] ?: return@all false
                    (sides.first == value && sides.second in ofElements) ||
                        (sides.second == value && sides.first in ofElements)
                }
                if (chosen) listed += value
            }
        }
        return listed
    }

    private fun wordOf(literals: IntArray): List<Int> = List(literals.size) { rootOf(literals[it]) }

    private fun rootOf(literal: Int): Int {
        var root = session.resolveRootLiteral(literal)
        while (true) {
            val parent = literalParents.getOrDefault(Lit.variable(root), Lit.NONE)
            if (parent == Lit.NONE) break
            root = session.resolveRootLiteral(if (Lit.isPositive(root)) parent else Lit.negate(parent))
        }
        val variable = Lit.variable(literal)
        if (Lit.variable(root) != variable) {
            literalParents.put(variable, if (Lit.isPositive(literal)) root else Lit.negate(root))
        }
        return root
    }

    private fun equateLiterals(left: Int, right: Int) {
        control.polynomialSourceCheckpoint(1)
        val first = rootOf(left)
        val second = rootOf(right)
        if (Lit.variable(first) == Lit.variable(second)) return
        // The constant stays a root.
        val (child, parent) = if (first == session.trueLiteral || first == session.falseLiteral) second to first
        else first to second
        literalParents.put(Lit.variable(child), if (Lit.isPositive(child)) parent else Lit.negate(parent))
    }

    private fun columnRoot(column: Int): Int {
        var root = column
        while (true) root = columnParents.getOrDefault(root, -1).takeIf { it >= 0 } ?: break
        if (root != column) columnParents.put(column, root)
        return root
    }

    // Learns from a form that is zero in every model that one column is a constant or that two are equal.
    private fun equateZero(form: Form) {
        control.polynomialSourceCheckpoint(1)
        val columns = form.terms.keys.toList()
        if (columns.size == 1) {
            columnValues.put(columns[0], (form.constant * form.terms.getValue(columns[0]).reciprocal()).negated())
        } else if (columns.size == 2 && form.constant.isZero &&
            form.terms.getValue(columns[0]) == form.terms.getValue(columns[1]).negated()
        ) {
            columnParents.put(columns[0], columns[1])
        }
    }

    private fun columnForm(column: Int): Form = formOf(intArrayOf(column), listOf(BigFraction.ONE), BigFraction.ZERO)

    private fun formOf(row: ProblemRecorder.Row): Form = formOf(row.columns, row.coefficients, row.bound.negated())

    private fun formOf(columns: IntArray, coefficients: List<BigFraction>, constant: BigFraction): Form {
        val terms = HashMap<Int, BigFraction>()
        var sum = constant
        for ((index, column) in columns.withIndex()) {
            val root = columnRoot(column)
            val value = columnValues[root]
            if (value == null) terms.addTerm(root, coefficients[index]) else sum += coefficients[index] * value
        }
        return Form(terms, sum)
    }

    private fun subtract(left: Form, right: Form): Form {
        val terms = HashMap(left.terms)
        for ((column, coefficient) in right.terms) terms.addTerm(column, coefficient.negated())
        return Form(terms, left.constant - right.constant)
    }

    // The form up to a factor, so that one form stands for all that are zero at the same points.
    private fun scaled(form: Form): Form {
        val first = form.terms.keys.minOrNull() ?: return form
        val scale = form.terms.getValue(first).reciprocal()
        return Form(form.terms.mapValues { (_, coefficient) -> coefficient * scale }, form.constant * scale)
    }

    private fun HashMap<Int, BigFraction>.addTerm(column: Int, coefficient: BigFraction) {
        val sum = (this[column] ?: BigFraction.ZERO) + coefficient
        if (sum.isZero) remove(column) else this[column] = sum
    }
}
