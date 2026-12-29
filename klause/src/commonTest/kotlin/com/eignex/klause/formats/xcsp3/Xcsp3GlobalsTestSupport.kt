package com.eignex.klause.formats.xcsp3

import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.solution.Assumptions
import kotlin.random.Random
import kotlin.test.assertNotNull

internal fun parse(constraints: String, vars: String): Xcsp3Problem = Xcsp3.parse(
    "<instance><variables>$vars</variables><constraints>$constraints</constraints></instance>",
)

internal fun factorsOf(parsed: Xcsp3Problem): List<Factor> = parsed.problem.factors.toList()

internal fun solutions(parsed: Xcsp3Problem, n: Int): Set<List<Long>> = parsed.problem.solutions(n)

internal fun sweptState(
    parsed: Xcsp3Problem,
    values: Map<String, Long>,
    assumptions: Assumptions = Assumptions.None,
    owned: Int = -1,
): LocalSearchState {
    val problem = parsed.problem
    val state = LocalSearchState(LocalSearchModel.open(problem), Random(5), assumptions)
    for ((name, value) in values) state.assignment.setInt(parsed.intVarNames.getValue(name), value)
    val sweep = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
    state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
    if (owned >= 0) state.moveSink.setOwners(IntArray(problem.numIntVars) { if (it == owned) 7 else -1 })
    sweep.sweep(state.assignment, state.rootDomains, problem.factors)
    state.recompute()
    return state
}
