package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.graph.foldTree
import com.eignex.util.graph.graphsEqual

internal fun SmtSort.children(): List<SmtSort> = when (this) {
    is SmtSort.Array -> listOf(index, element)
    is SmtSort.Uninterpreted -> arguments
    else -> emptyList()
}

// Sort structure may be deeply nested; traversal, equality and hashing use work stacks.
internal fun SmtSort.checkpointStructure(control: ExecutionControl) {
    checkpointStructure { control.polynomialSourceCheckpoint(1) }
}

internal fun SmtSort.checkpointStructure(checkpoint: () -> Unit) {
    forEachPart { checkpoint() }
}

internal fun smtSortContainsAnyNamed(root: SmtSort, names: Set<String>, step: () -> Unit): Boolean {
    if (names.isEmpty()) return false
    root.forEachPart {
        step()
        if (it is SmtSort.Uninterpreted && smtSymbol(it.name) in names) return true
    }
    return false
}

private inline fun SmtSort.forEachPart(visit: (SmtSort) -> Unit) {
    visit(this)
    val parts = children()
    if (parts.isEmpty()) return
    val work = ArrayDeque(parts)
    while (work.isNotEmpty()) {
        val sort = work.removeLast()
        visit(sort)
        work.addAll(sort.children())
    }
}

internal fun smtSortsEqual(left: SmtSort, right: SmtSort): Boolean =
    graphsEqual(left, right, { it.children() }) { first, second ->
        when (first) {
            is SmtSort.Array -> second is SmtSort.Array
            is SmtSort.Uninterpreted -> second is SmtSort.Uninterpreted && first.name == second.name
            else -> first == second
        }
    }

internal fun smtSortHashCode(root: SmtSort): Int = foldTree(root, {}, { it.children() }) { sort, operands ->
    when (sort) {
        is SmtSort.Array -> 31 * operands[0] + operands[1]
        is SmtSort.Uninterpreted -> 31 * sort.name.hashCode() + operands.fold(1) { hash, child -> 31 * hash + child }
        else -> sort.hashCode()
    }
}
