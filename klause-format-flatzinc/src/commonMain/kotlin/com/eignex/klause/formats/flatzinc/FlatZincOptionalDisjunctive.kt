package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.LinearOp

internal fun FlatZincCompiler.emitVariableOptionalDisjunctive(c: FznConstraint) {
    expectArity(c, 3)
    val presents = evalBoolVarArray(c.args[0])
    val starts = evalIntVarArray(c.args[1])
    val durationVars = evalIntVarArray(c.args[2])
    if (presents.size != starts.size || durationVars.size != starts.size) {
        failHere("${c.name} arrays must have the same length")
    }
    // The source requires nonnegative durations even for absent tasks.
    val durations = LongArray(durationVars.size) { intDomains[durationVars[it]].max }
    if (durations.any { it < 0L }) return postFalseFactor()
    for (v in durationVars) {
        if (intDomains[v].min < 0L) factors.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.GE, 0L))
    }
    if (starts.size > 1) factors.add(Cumulative.unary(starts, durations, presents, durationVars))
}
