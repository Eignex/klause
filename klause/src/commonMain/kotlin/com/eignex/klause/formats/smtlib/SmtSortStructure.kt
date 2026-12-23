package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldTree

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
    if (children().isEmpty()) {
        checkpoint()
        return
    }
    val work = ArrayDeque<SmtSort>()
    work.addLast(this)
    while (work.isNotEmpty()) {
        checkpoint()
        work.addAll(work.removeLast().children())
    }
}

internal fun smtSortsEqual(left: SmtSort, right: SmtSort): Boolean {
    val work = ArrayDeque<Pair<SmtSort, SmtSort>>()
    work.addLast(left to right)
    while (work.isNotEmpty()) {
        val (first, second) = work.removeLast()
        if (first === second) continue
        when (first) {
            is SmtSort.Array -> {
                if (second !is SmtSort.Array) return false
                work.addLast(first.element to second.element)
                work.addLast(first.index to second.index)
            }
            is SmtSort.Uninterpreted -> {
                if (second !is SmtSort.Uninterpreted || first.name != second.name ||
                    first.arguments.size != second.arguments.size) return false
                for (index in first.arguments.indices) work.addLast(first.arguments[index] to second.arguments[index])
            }
            is SmtSort.BitVector -> if (second !is SmtSort.BitVector || first.width != second.width) return false
            is SmtSort.FloatingPoint -> if (second !is SmtSort.FloatingPoint ||
                first.exponentBits != second.exponentBits ||
                first.significandBits != second.significandBits
            ) return false
            SmtSort.RoundingMode -> if (second != SmtSort.RoundingMode) return false
            else -> return false
        }
    }
    return true
}

internal fun smtSortHashCode(root: SmtSort): Int = foldTree(root, {}, { it.children() }) { sort, operands ->
    when (sort) {
        is SmtSort.Array -> 31 * operands[0] + operands[1]
        is SmtSort.Uninterpreted -> 31 * sort.name.hashCode() + operands.fold(1) { hash, child -> 31 * hash + child }
        else -> sort.hashCode()
    }
}
