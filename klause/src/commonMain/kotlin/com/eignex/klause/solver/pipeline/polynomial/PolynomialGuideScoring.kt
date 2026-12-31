package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.BuiltInScoringProjectionProvider
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.MoveSource
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.util.WorkMeter

// A failed repair can bump weights and restart the next pick without touching an operator score.
// Count each generator visit, even when it cannot produce a move, and the candidates it offers.
internal fun LocalSearchRecipe.chargingProposalsTo(meter: WorkMeter?): LocalSearchRecipe {
    if (meter == null) return this
    fun SourceDrivenStrategy.charging() = copy(
        sources = sources.map {
            ConfiguredSource(GuideSource(it.source, meter), it.cap, it.enabled, it.stallGated, it.phase)
        },
    )
    return LocalSearchRecipe(label, strategy.charging(), optimizeStrategy?.charging(), perMoveInvariants)
}

private class GuideSource(private val source: MoveSource, private val meter: WorkMeter) : MoveSource by source {
    override fun generate(state: LocalSearchState, sink: MoveSink) {
        val proposed = sink.countAdded { source.generate(state, this) }
        meter.charge(1L + proposed)
    }
}

// A violated guide can keep proposing moves without ever asking for source completion. Charge its arithmetic
// to the same invocation, including the scores inspected while choosing a move.
internal fun Problem.meteredPolynomialGuide(meter: WorkMeter): LocalSearchModel {
    val scoring = ScoringProjectionProvider { factor ->
        val original = BuiltInScoringProjectionProvider.select(factor)
            ?: if (factor is Propagator) BuiltInScoringProjectionProvider.propagationOnlyProjection else null
        // The walk reads linear invariants directly to maintain discrete-to-real bridges and solve equations.
        if (original == null || (factor !is Product && factor !is Power)) original else {
            ScoringProjection(original.capability, original.assignmentCheck, original.inertReason) { view, domains ->
                GuideScore(original.create(view, domains), view, meter)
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
    // Count the inputs and output, the operator and its residual. A real residual scales both operands,
    // subtracts and compares. An integer power multiplies on set bits and squares between bits.
    private val visits: Long = run {
        val reads = if (factor is Power) 2L else 3L
        val arithmetic = if (factor is Power && factor.base is Power.Coordinate.Integer) {
            val exponent = factor.exponent
            exponent.countOneBits() + (Int.SIZE_BITS - exponent.countLeadingZeroBits() - 1).coerceAtLeast(0)
        } else 1
        val residual = if (factor.variables.reals.isEmpty()) 1L else 4L
        reads + arithmetic + residual
    }

    // Only the mixed product reuses the saved degree when scoring a proposed value.
    private val deltaVisits = if (factor is Product && factor.kind == Product.Kind.MIXED) visits else 2 * visits

    override fun initialize(state: LocalSearchState, factorId: Int) {
        // A probe can propagate a whole chain of defined outputs without rescoring the operators.
        // Keep the walk's slice counters and bill the same visits to the containing arithmetic allowance.
        val current = state.inspectionWork
        if (current !is GuideInspections) state.inspectionWork = GuideInspections(current, meter)
        state.chargeFactorRefreshes = true
        score.initialize(state, factorId)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        meter.charge(visits)
        score.proposeRepairMoves(state, factorId, sink)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        meter.charge(visits)
        return score.isViolated(state, factorId)
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        meter.charge(visits)
        return score.violationDegree(state, factorId)
    }

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        meter.charge(deltaVisits)
        return score.deltaIfRealSet(state, factorId, realVar, newValue)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        meter.charge(deltaVisits)
        return score.deltaIfIntSet(state, factorId, intVar, newValue)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        meter.charge(deltaVisits)
        return score.deltaIfBoolFlipped(state, factorId, boolVar)
    }
}

private class GuideInspections(private val slice: WorkMeter?, private val guide: WorkMeter) : WorkMeter {
    override fun charge(units: Long) {
        slice?.charge(units)
        guide.charge(units)
    }
}
