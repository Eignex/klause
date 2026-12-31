package com.eignex.klause.factor

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit

// Visits every variable the factor reads. A clause is read off its literals, which spares building its variable list.
@InternalKlauseApi
inline fun Factor.forEachVariable(
    onBool: (Int) -> Unit,
    onInt: (Int) -> Unit = {},
    onReal: (Int) -> Unit = {},
) {
    if (this is Clause && !tautological) {
        for (literal in literals) onBool(Lit.variable(literal))
    } else {
        for (variable in boolVars) onBool(variable)
        for (variable in intVars) onInt(variable)
        for (variable in variables.reals) onReal(variable)
    }
}

// How many visits `forEachVariable` makes.
@InternalKlauseApi
val Factor.variableVisits: Long
    get() = if (this is Clause && !tautological) {
        literals.size.toLong()
    } else {
        boolVars.size.toLong() + intVars.size + variables.reals.size
    }
