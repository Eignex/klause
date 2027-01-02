package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit

@InternalKlauseApi
fun appendClauseViolationDefinition(
    literals: IntArray,
    violation: Int,
    append: (Clause) -> Unit,
): BoolFoldDefinition {
    val guard = Lit.make(violation, positive = true)
    append(Clause(intArrayOf(guard) + literals))
    for (literal in literals) append(Clause(intArrayOf(Lit.negate(guard), Lit.negate(literal))))
    return BoolFoldDefinition.takeLiterals(
        violation, literals.map { Lit.negate(it) }.distinct().toIntArray(), isAnd = true,
    )
}
