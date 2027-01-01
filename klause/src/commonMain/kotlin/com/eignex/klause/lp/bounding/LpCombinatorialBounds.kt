package com.eignex.klause.lp.bounding

import com.eignex.klause.bound.BoundWorkFunding
import com.eignex.klause.bound.CumulativeEnergeticBound
import com.eignex.klause.bound.CumulativeFlowBound
import com.eignex.klause.bound.LagrangianBound
import com.eignex.klause.bound.LagrangianDualBound
import com.eignex.klause.bound.SchedulingFeasibilityBound
import com.eignex.klause.bound.linearBoundDominates
import com.eignex.klause.bound.linearLowerBound
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.SchedulingView
import com.eignex.klause.factor.scheduling.prepareSchedulingViews
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.resources.BOUND_WORK_PER_CHECK
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.numeric.ceilDivLong
import com.eignex.klause.util.work.CONSTRUCTION_BATCH_SIZE
import kotlin.math.abs

internal class LpCombinatorialBounds(private val engine: LpEngine) {
    private val problem = engine.problem
    private val objective = engine.objective
    private val params get() = engine.params
    private var linearApplicable = true
    private var energetic: SchedulingCheck? = null
    private var flow: SchedulingCheck? = null
    private var lagrangian: LagrangianArm? = null

    fun preparation(): Iterator<Unit> = sequence {
        if (params.lpPlan.lagrangian) {
            val owner = LagrangianBound(problem, objective, deferred = true)
            owner.preparation().forEach { yield(Unit) }
            if (owner.applicable) lagrangian = LagrangianArm(owner)
        }
        if (params.lpPlan.energeticReasoning) {
            val factors = ArrayList<Cumulative>()
            for (fid in problem.factors.indices) {
                val factor = problem.factors[fid]
                if (factor is Cumulative) factors.add(factor)
                if ((fid + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            }
            val bound = CumulativeEnergeticBound(problem, factors)
            if (bound.applicable) energetic = SchedulingCheck(bound, params.lpPlan.energeticEvery)
        }
        if (params.lpPlan.cumulativeFlow) {
            val views = prepareSchedulingViews(problem)
            val bounded = ArrayList<SchedulingView>()
            for (i in views.indices) {
                if (views[i].starts.size >= 2) bounded.add(views[i])
                if ((i + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            }
            val bound = CumulativeFlowBound(problem, bounded)
            if (bound.applicable) flow = SchedulingCheck(bound, params.lpPlan.cumulativeFlowEvery)
        }
        for (v in objective.realCoefficientValues.indices) {
            if (objective.realCoefficientValues[v] != 0.0) {
                linearApplicable = false
                break
            }
            if ((v + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
        }
    }.iterator()

    fun prune(session: PropagationSession, effectiveBound: Double): Boolean =
        (linearApplicable && linearPrune(session, effectiveBound)) ||
            energetic?.prune(session) == true || flow?.prune(session) == true ||
            lagrangian?.prune(session, effectiveBound) == true

    private fun linearPrune(session: PropagationSession, effectiveBound: Double): Boolean {
        if (effectiveBound >= engine.heldObjectiveCutoff) return false
        if (!effectiveBound.isFinite() || abs(effectiveBound) >= MAX_EXACT_INTEGER_DOUBLE) {
            return linearBoundDominates(objective, session, effectiveBound)
        }
        val lower = linearLowerBound(objective, session)
        if (lower == Long.MIN_VALUE || lower < effectiveBound) return false
        recordLowerBound(lower)
        return true
    }

    private fun recordLowerBound(lower: Long) {
        // Larger integers may round up, so keep the cutoff as the recorded bound.
        if (abs(lower.toDouble()) < MAX_EXACT_INTEGER_DOUBLE) engine.recordPruneBound(lower.toDouble())
    }

    private inner class SchedulingCheck(
        private val bound: SchedulingFeasibilityBound,
        private val checkEvery: Int,
    ) {
        private var checkCounter = 0
        private val funding = BoundWorkFunding(BOUND_WORK_PER_CHECK)

        fun prune(session: PropagationSession): Boolean {
            val budget = funding.observeCheck()
            if (checkCounter++ % checkEvery != 0 || budget <= 0L) return false
            val outcome = bound.check(session, params.cancellation, budget)
            funding.recordOutcome(outcome.workSpent, outcome.completed)
            if (!outcome.infeasible) return false
            engine.recordPruneBound(Double.POSITIVE_INFINITY)
            engine.sink.scheduling.observeEnergeticPrune()
            engine.lpNogoods?.let { pool -> outcome.explanation?.invoke()?.let { pool.add(it) } }
            return true
        }
    }

    private inner class LagrangianArm(private val bound: LagrangianDualBound) {
        private var multipliers = LongArray(bound.multiplierCount)
        private val funding = BoundWorkFunding(BOUND_WORK_PER_CHECK)

        fun prune(session: PropagationSession, effectiveBound: Double): Boolean {
            val budget = funding.observeCheck()
            if (budget <= 0L) return false
            val outcome = bound.evaluateBound(
                session = session,
                incumbent = effectiveBound,
                startMultipliers = multipliers,
                iterations = params.lpPlan.lagrangianIterations,
                cancellation = params.cancellation,
                workBudget = budget,
            )
            funding.recordOutcome(outcome.workSpent, outcome.completed)
            val res = outcome.result ?: return false
            multipliers = res.multipliers
            if (res.prune) {
                if (res.infeasible) {
                    engine.recordPruneBound(Double.POSITIVE_INFINITY)
                } else {
                    recordLowerBound(ceilDivLong(res.boundNumerator, res.denominator))
                }
                engine.sink.scheduling.observeLagrangianPrune()
            }
            return res.prune
        }
    }
}
