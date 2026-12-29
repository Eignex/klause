package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.localsearch.BuiltInScoringProjectionProvider
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.localsearch.VariableJumpInvariant
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.util.WorkMeter

// A violated guide can keep proposing moves without ever asking for source completion. Charge its arithmetic
// to the same invocation, including the scores inspected while choosing a move.
internal fun Problem.meteredPolynomialGuide(meter: WorkMeter): LocalSearchModel {
    val scoring = ScoringProjectionProvider { factor ->
        val original = BuiltInScoringProjectionProvider.select(factor)
        if (original == null || original.capability == ScoringCapability.INERT) original else {
            ScoringProjection(original.capability, original.assignmentCheck, original.inertReason) { view, domains ->
                val invariant = original.create(view, domains)
                val metered = GuideScore(invariant, view, meter)
                if (invariant is VariableJumpInvariant) {
                    object : Invariant by metered, VariableJumpInvariant by invariant {}
                } else metered
            }
        }
    }
    return LocalSearchModel.open(this, FactorProjectionProviders(scoring = scoring).prepare(this))
}

private class GuideScore(
    private val score: Invariant,
    factor: Factor,
    private val meter: WorkMeter,
) : Invariant by score {
    // One visit per coordinate and one comparison for a row. A delta compares two scores.
    private val visits = 1L + factor.intVars.size + factor.boolVars.size + factor.variables.reals.size

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        meter.charge(visits)
        return score.violationDegree(state, factorId)
    }

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        meter.charge(2 * visits)
        return score.deltaIfRealSet(state, factorId, realVar, newValue)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        meter.charge(2 * visits)
        return score.deltaIfIntSet(state, factorId, intVar, newValue)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        meter.charge(2 * visits)
        return score.deltaIfBoolFlipped(state, factorId, boolVar)
    }
}
