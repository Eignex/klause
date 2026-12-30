package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.CpRestrictionDecision
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.collections.IntArrayList

private fun assumptionsToDecisions(assumptions: Assumptions): List<SearchDecision> {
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

// The decisions one set of assumptions asserts above the root, and how many of them the trail holds.
internal class AssumptionBinding(val assumptions: Assumptions, val decisions: List<SearchDecision>, var asserted: Int) {
    val pending: Boolean get() = asserted < decisions.size
}

// Rebinds assumptions above a stable root by preserving the longest shared prefix on the search trail. What is learned
// between [conditionLearning] and the next [prepare] holds only under the binding in place.
internal class RepairAssumptionBinder(private val finite: FiniteTraversal) {
    private val cp get() = finite.cp
    private val session get() = finite.session
    private val appliedDecisions = ArrayList<SearchDecision>()
    private val appliedLevels = IntArrayList()

    // Shared and native levels of the binding top while a binding conditions learning, else -1.
    private var sharedTop = -1
    private var nativeTop = -1
    val conditionsLearning: Boolean get() = sharedTop >= 0

    // Retracts to the prefix [assumptions] share with the binding in place. [withholdsExports] is what the session does
    // while no binding conditions learning.
    fun prepare(
        assumptions: Assumptions,
        withholdsExports: Boolean,
        onEndConditioning: () -> Unit = {},
    ): AssumptionBinding {
        val desired = assumptionsToDecisions(assumptions)
        var keep = 0
        if (!cp.session.fixpointCancelled) {
            while (keep < appliedDecisions.size && keep < desired.size && appliedDecisions[keep] == desired[keep]) {
                keep++
            }
            val ceiling = minOf(session.decisionLevel, keptLevel())
            while (keep > 0 && appliedLevels[keep - 1] > ceiling) keep--
        }
        val targetLevel = if (keep == 0) 0 else appliedLevels[keep - 1]
        session.popTo(targetLevel)
        if (keep < appliedDecisions.size) {
            appliedDecisions.subList(keep, appliedDecisions.size).clear()
            appliedLevels.truncateTo(keep)
        }
        endConditioning(withholdsExports, onEndConditioning)
        return AssumptionBinding(assumptions, desired, keep)
    }

    // The highest shared level whose native level lies below the binding top. Retracting to it removes every fact a
    // row learned under the binding, or a reason that skipped the binding's facts, could have produced.
    private fun keptLevel(): Int {
        if (sharedTop < 0) return Int.MAX_VALUE
        var level = sharedTop
        while (level > 0 && cp.nativeLevelOf(level) >= nativeTop) level--
        return level
    }

    // Everything learned from here on holds only under the binding just asserted: analysis drops the binding's facts,
    // and the session withholds its exports until the binding ends. A binding that put no native level above the
    // root conditions nothing, and its learning stays global as it always was.
    fun conditionLearning() {
        val shared = session.decisionLevel
        if (shared == 0) return
        val native = cp.nativeLevelOf(shared)
        if (native <= cp.nativeLevelOf(0)) return
        sharedTop = shared
        nativeTop = native
        cp.session.beginBindingScope(native)
        session.beginBindingScope()
        cp.session.withholdsExports = true
    }

    // The trail has retracted to [keptLevel], so no row learned under the binding is still a reason.
    private fun endConditioning(withholdsExports: Boolean, onEndConditioning: () -> Unit) {
        if (sharedTop < 0) return
        check(session.decisionLevel <= keptLevel())
        sharedTop = -1
        nativeTop = -1
        cp.session.endBindingScope()
        session.endBindingScope()
        // A pending relaxation nogood was found under the ended binding, so draining it later would scope it to
        // the next binding or admit it outside any. Dropping it loses only that clause.
        onEndConditioning()
        cp.session.withholdsExports = withholdsExports
    }

    // Asserts the next decision of [binding], or leaves the trail and the binding as they were.
    fun pushNext(binding: AssumptionBinding): ComponentResult {
        val decision = binding.decisions[binding.asserted]
        val beforeLevel = session.decisionLevel
        val result = session.push(decision)
        if (result is ComponentResult.Consistent) {
            appliedDecisions.add(decision)
            appliedLevels.add(session.decisionLevel)
            binding.asserted++
        } else if (session.decisionLevel > beforeLevel) {
            session.popTo(beforeLevel)
        }
        return result
    }
}
