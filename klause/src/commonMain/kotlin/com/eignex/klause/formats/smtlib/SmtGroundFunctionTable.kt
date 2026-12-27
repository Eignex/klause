package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal class SmtGroundFunctionDomains(commands: List<SExpr>, identities: Map<SmtSort.Uninterpreted, List<String>>,
    private val cancellation: ExecutionControl) {
    private val sorts = HashMap<String, SmtSort.Uninterpreted>()
    private val representatives = HashMap<SmtSort.Uninterpreted, Set<String>>()
    private val covered = HashSet<String>()

    init {
        for ((sort, names) in identities) {
            sort.checkpointStructure(cancellation)
            for (name in names) {
                step()
                sorts[name] = sort
            }
        }
        val memberships = ArrayList<List<SExpr>>()
        visitConjuncts(commands) { operator, conjunct ->
            when (operator) {
                "distinct" -> noteRepresentatives(conjunct.items.subList(1, conjunct.items.size))
                "or" -> memberships += conjunct.items.subList(1, conjunct.items.size)
                "=" -> if (conjunct.items.size == 3) memberships += listOf(conjunct)
            }
        }
        for (domain in representatives.values) {
            poll()
            covered.addAll(domain)
        }
        for (membership in memberships) {
            poll()
            noteMembership(membership)
        }
    }

    fun parameters(sorts: List<SmtSort>): List<Set<String>>? {
        val domains = ArrayList<Set<String>>(sorts.size)
        for (sort in sorts) {
            step()
            if (sort !is SmtSort.Uninterpreted) return null
            domains += representatives[sort] ?: return null
        }
        return domains
    }

    fun hasDomain(sort: SmtSort): Boolean = sort is SmtSort.Uninterpreted && sort in representatives

    fun markCovered(name: String) {
        covered += name
    }

    fun covers(name: String): Boolean = name in covered

    private fun noteRepresentatives(operands: List<SExpr>) {
        val first = (operands.firstOrNull() as? SExpr.Atom)?.text ?: return
        val sort = sorts[first] ?: return
        if (operands.size <= maxOf(1, representatives[sort]?.size ?: 0)) return
        val distinct = LinkedHashSet<String>()
        for (operand in operands) {
            step()
            val name = (operand as? SExpr.Atom)?.text ?: return
            if (sorts[name] != sort || !distinct.add(name)) return
        }
        representatives[sort] = distinct
    }

    private fun noteMembership(disjuncts: List<SExpr>) {
        val first = disjuncts.firstOrNull()?.binaryEquality() ?: return
        for (coordinate in listOf(first.first, first.second)) {
            val sort = sorts[coordinate] ?: continue
            val domain = representatives[sort] ?: continue
            if (coordinate !in covered && disjuncts.all { expression ->
                    step()
                    val equality = expression.binaryEquality() ?: return@all false
                    (equality.first == coordinate && equality.second in domain) ||
                        (equality.second == coordinate && equality.first in domain)
                }
            ) covered += coordinate
        }
    }

    private fun visitConjuncts(commands: List<SExpr>, visit: (String, SExpr.SList) -> Unit) {
        val pending = ArrayDeque<SExpr>()
        for (command in commands.asReversed()) {
            step()
            if (command is SExpr.SList && command.items.firstOrNull() == SExpr.Atom("assert")) {
                pending.addLast(command.items[1])
            }
        }
        val visited = HashSet<SmtExpressionIdentity>()
        while (pending.isNotEmpty()) {
            step()
            val conjunct = pending.removeLast() as? SExpr.SList ?: continue
            if (!visited.add(SmtExpressionIdentity(conjunct))) continue
            val head = (conjunct.items.firstOrNull() as? SExpr.Atom)?.text ?: continue
            if (head == "and") {
                for (index in conjunct.items.lastIndex downTo 1) {
                    poll()
                    pending.addLast(conjunct.items[index])
                }
            } else visit(head, conjunct)
        }
    }

    private fun step() = cancellation.polynomialSourceCheckpoint(1)

    private fun poll() {
        if (cancellation()) throw PolynomialSourceInterrupted()
    }
}

internal class SmtGroundFunctionTable private constructor(private val parameters: List<Set<String>>,
    private val entries: Map<List<String>, String>, private val anchors: Map<List<String>, String>,
    private val cancellation: ExecutionControl) {
    fun covers(arguments: List<String>, domains: SmtGroundFunctionDomains): Boolean = arguments.all {
        step()
        domains.covers(it)
    }

    fun representativeResultsCovered(domains: SmtGroundFunctionDomains): Boolean = anchors.values.all {
        step()
        domains.covers(it)
    }

    fun emit(output: MutableList<SExpr>, fresh: () -> SExpr.Atom) {
        // A shared suffix lookup also serves applications with the same suffix and a different prefix.
        val selected = HashMap<List<String>, SExpr.Atom>()
        fun lookup(arguments: List<String>): SExpr.Atom {
            step()
            anchors[arguments]?.let { return SExpr.Atom(it) }
            selected[arguments]?.let { return it }
            val index = arguments.indices.first { arguments[it] !in parameters[it] }
            val representatives = parameters[index].toList()
            val tuple = arguments.toMutableList()
            fun branch(representative: String): SExpr.Atom {
                tuple[index] = representative
                return lookup(tuple.toList())
            }
            // Coverage makes the final representative the remaining case.
            var value: SExpr = branch(representatives.last())
            for (representative in representatives.dropLast(1).asReversed()) {
                poll()
                val guard = form("=", SExpr.Atom(arguments[index]), SExpr.Atom(representative))
                value = form("ite", guard, branch(representative), value)
            }
            val result = entries[arguments]?.let { SExpr.Atom(it) } ?: fresh()
            output += form("assert", form("=", result, value))
            selected[arguments] = result
            return result
        }
        for (arguments in entries.keys) {
            poll()
            lookup(arguments)
        }
    }

    private fun step() = cancellation.polynomialSourceCheckpoint(1)

    private fun poll() {
        if (cancellation()) throw PolynomialSourceInterrupted()
    }

    companion object {
        fun create(parameters: List<Set<String>>, entries: Map<List<String>, String>,
            cancellation: ExecutionControl): SmtGroundFunctionTable? {
            var size = 1
            for (representatives in parameters) {
                cancellation.polynomialSourceCheckpoint(1)
                if (size > entries.size / representatives.size) return null
                size *= representatives.size
            }
            val anchors = entries.filterKeys { arguments ->
                cancellation.polynomialSourceCheckpoint(1)
                arguments.indices.all { arguments[it] in parameters[it] }
            }
            if (anchors.size != size) return null
            return SmtGroundFunctionTable(parameters, entries, anchors, cancellation)
        }
    }
}

private fun SExpr.binaryEquality(): Pair<String, String>? {
    val items = (this as? SExpr.SList)?.items ?: return null
    if (items.size != 3 || items[0] != SExpr.Atom("=")) return null
    val left = (items[1] as? SExpr.Atom)?.text ?: return null
    val right = (items[2] as? SExpr.Atom)?.text ?: return null
    return left to right
}

private fun form(head: String, vararg args: SExpr): SExpr.SList = SExpr.SList(listOf(SExpr.Atom(head)) + args)
