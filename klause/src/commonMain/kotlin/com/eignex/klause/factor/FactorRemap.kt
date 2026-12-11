package com.eignex.klause.factor

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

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
