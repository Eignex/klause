package com.eignex.klause.factor

import com.eignex.klause.ir.Lit

internal fun IntArray.sortedLitVars(): IntArray {
    val vars = IntArray(size)
    var count = 0
    for (literal in this) {
        val variable = Lit.variable(literal)
        if (count == 0 || vars[count - 1] != variable) vars[count++] = variable
    }
    return if (count == size) vars else vars.copyOf(count)
}

internal fun IntArray.litVars(vararg extra: Int): IntArray {
    val seen = LinkedHashSet<Int>()
    for (v in extra) seen.add(v)
    for (lit in this) seen.add(Lit.variable(lit))
    val out = IntArray(seen.size)
    var i = 0
    for (v in seen) out[i++] = v
    return out
}
