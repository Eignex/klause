package com.eignex.klause.factor

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// The primitive table needs two slots per key and doubles its signed array size when it grows.
private const val MAX_PRIMITIVE_SCOPE_KEYS = 1L shl 29

internal fun IntArray.sortedLitVars(): IntArray {
    val vars = IntArray(size)
    var count = 0
    for (literal in this) {
        val variable = Lit.variable(literal)
        if (count == 0 || vars[count - 1] != variable) vars[count++] = variable
    }
    return if (count == size) vars else vars.copyOf(count)
}

// Each variable appears once: a move that walks a scope would flip a repeated variable once per position, and an even
// count cancels to no move.
@InternalKlauseApi
fun IntArray.litVars(vararg extra: Int): IntArray {
    val count = size.toLong() + extra.size
    if (count <= 8) return smallLitVars(extra)
    if (count > MAX_PRIMITIVE_SCOPE_KEYS) return orderedLitVars(extra)
    val seen = IntHashSet()
    val variables = IntArrayList()
    for (variable in extra) {
        if (seen.add(variable)) variables.add(variable)
    }
    for (literal in this) {
        val variable = Lit.variable(literal)
        if (seen.add(variable)) variables.add(variable)
    }
    return variables.toIntArray()
}

private fun IntArray.smallLitVars(extra: IntArray): IntArray {
    val vars = IntArray(extra.size + size)
    var count = 0
    outer@ for (i in vars.indices) {
        val variable = if (i < extra.size) extra[i] else Lit.variable(this[i - extra.size])
        for (j in 0 until count) if (vars[j] == variable) continue@outer
        vars[count++] = variable
    }
    return if (count == vars.size) vars else vars.copyOf(count)
}

private fun IntArray.orderedLitVars(extra: IntArray): IntArray {
    val seen = LinkedHashSet<Int>()
    for (variable in extra) seen.add(variable)
    for (literal in this) seen.add(Lit.variable(literal))
    return seen.toIntArray()
}
