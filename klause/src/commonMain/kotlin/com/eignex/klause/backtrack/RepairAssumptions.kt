package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.CpRestrictionDecision
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.util.collections.IntArrayList

internal fun assumptionsToDecisions(assumptions: Assumptions): List<SearchDecision> {
    val deductions = assumptions.deductions
    val total = assumptions.numBools + assumptions.numInts +
        deductions.intMinKeys.size + deductions.intMaxKeys.size +
        deductions.intHoleVarIds.size + deductions.intSetKeys.size
    if (total == 0) return emptyList()
    val decisions = ArrayList<SearchDecision>(total)
    assumptions.forEachBool { id, value -> decisions.add(SearchDecision.Bool(Lit.make(id, value))) }
    assumptions.forEachInt { id, value -> decisions.add(SearchDecision.IntEqual(id, value)) }
    for (i in deductions.intMinKeys.indices) {
        decisions.add(SearchDecision.IntAtLeast(deductions.intMinKeys[i], deductions.intMinValues[i]))
    }
    for (i in deductions.intMaxKeys.indices) {
        decisions.add(SearchDecision.IntAtMost(deductions.intMaxKeys[i], deductions.intMaxValues[i]))
    }
    for (i in deductions.intHoleVarIds.indices) {
        decisions.add(
            SearchDecision.Theory(
                CpRestrictionDecision.ExcludeValue(deductions.intHoleVarIds[i], deductions.intHoleValues[i]),
            ),
        )
    }
    for (i in deductions.intSetKeys.indices) {
        decisions.add(
            SearchDecision.Theory(
                CpRestrictionDecision.RestrictSurvivors(deductions.intSetKeys[i], deductions.intSetSurvivorsAt(i)),
            ),
        )
    }
    return decisions
}

// Rebinds assumptions above a stable root by preserving the longest shared prefix on the search trail.
internal class RepairAssumptionBinder {
    private val appliedDecisions = ArrayList<SearchDecision>()
    private val appliedLevels = IntArrayList()

    // [keptLevel] caps the shared level the retained prefix may reach.
    fun prepare(
        session: SearchSession,
        desired: List<SearchDecision>,
        forceReset: Boolean,
        keptLevel: Int = Int.MAX_VALUE,
    ): Int {
        var keep = 0
        if (!forceReset) {
            while (keep < appliedDecisions.size && keep < desired.size && appliedDecisions[keep] == desired[keep]) {
                keep++
            }
            val ceiling = minOf(session.decisionLevel, keptLevel)
            while (keep > 0 && appliedLevels[keep - 1] > ceiling) keep--
        }
        val targetLevel = if (keep == 0) 0 else appliedLevels[keep - 1]
        session.popTo(targetLevel)
        if (keep < appliedDecisions.size) {
            appliedDecisions.subList(keep, appliedDecisions.size).clear()
            appliedLevels.truncateTo(keep)
        }
        return keep
    }

    fun pushOne(session: SearchSession, decision: SearchDecision): ComponentResult {
        val beforeLevel = session.decisionLevel
        val result = session.push(decision)
        if (result is ComponentResult.Consistent) {
            appliedDecisions.add(decision)
            appliedLevels.add(session.decisionLevel)
        } else if (session.decisionLevel > beforeLevel) {
            session.popTo(beforeLevel)
        }
        return result
    }
}
