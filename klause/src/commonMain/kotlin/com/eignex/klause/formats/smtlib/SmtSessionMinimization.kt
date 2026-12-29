package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.smt.SmtDescentEnd
import com.eignex.klause.theory.smt.SmtObjectiveDescent
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException

// Descends to the best model of the script of [arm], looking only for models cheaper than the best point known.
// Each model is completed before the descent goes on, so the pool always holds the point a proof is about.
//
// The script and the problem beside it have the same solutions, at the same costs. So a cost that no model undercuts
// bounds that problem as well, and it is the optimum once a checked assignment has it. A completion may differ from the
// model it started from, so its own cost counts and the cost of the model is never reported for it.
internal class SmtSessionMinimization(
    private val arm: SmtSessionArm,
    private val live: SmtLiveSession,
    params: TheoryParams,
    completion: SourcePointCompletion,
    private val pool: SourcePool,
) : SourceMinimization {
    private class Completed(val sample: Sample, val cost: BigFraction)

    private val host = SmtSessionHost(live, params, completion)
    private var model: SmtTermModel? = null
    private var point: SourcePoint? = null
    private var best: Completed? = null
    private var verdict: MinimizeResult? = null
    private var closed = false

    init {
        live.standing = { listOfNotNull(best?.cost, standingCost()).minOrNull() }
    }

    override var provedLimit: BigFraction? = null
        private set

    override val isDone: Boolean get() = verdict != null

    override val work: Long get() = host.work

    override val stats: SolveStats get() = host.stats

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        verdict?.let { return it }
        check(!closed) { "SMT session arm is closed" }
        host.beginSlice(global, sliceMillis, sliceNodes)
        val result = try {
            advance(onIncumbent)
        } catch (_: CancellationException) {
            unfinished(TerminationReason.Cancelled)
        } catch (_: PolynomialSourceInterrupted) {
            unfinished(TerminationReason.Cancelled)
        }
        if (result != null) {
            verdict = result
            close()
        }
        return result
    }

    private fun advance(onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? {
        while (true) {
            live.model?.takeIf { it !== model }?.let { found ->
                model = found
                point = arm.pointOf(checkNotNull(live.backend), found)
            }
            point?.let { found ->
                when (val extended = host.complete(found)) {
                    is SourceCompletion.Completed -> offer(extended.sample, onIncumbent)
                    SourceCompletion.Withheld -> Unit
                    SourceCompletion.Stopped ->
                        return if (host.stop()) unfinished(TerminationReason.Cancelled) else null
                }
                point = null
            }
            when (host.advance()) {
                SmtLiveState.Declined -> return unfinished(TerminationReason.RepresentationDeclined)
                SmtLiveState.Over -> return live.descent?.let(::conclusionOf)
                    ?: unfinished(if (host.stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted)
                // A descent pauses at each model as well.
                SmtLiveState.Paused -> if (live.model === model) {
                    return if (host.outOfDecisions) unfinished(TerminationReason.BudgetExhausted) else null
                }
            }
        }
    }

    private fun standingCost(): BigFraction? = pool.standing()?.let(pool.costOf)

    private fun offer(sample: Sample, onIncumbent: (MinimizeResult.WithSample) -> Unit) {
        val cost = pool.costOf(sample) ?: return
        if (best?.let { it.cost <= cost } == true) return
        best = Completed(sample, cost)
        onIncumbent(
            MinimizeResult.BestFound(sample, pool.reportedValueOf(sample), TerminationReason.BudgetExhausted, stats),
        )
    }

    private fun conclusionOf(descent: SmtObjectiveDescent): MinimizeResult = when (descent.end) {
        SmtDescentEnd.Infeasible -> MinimizeResult.Infeasible(stats = stats)
        SmtDescentEnd.Optimal, SmtDescentEnd.Exhausted -> optimumAt(checkNotNull(descent.bound))
        SmtDescentEnd.Unbounded -> (best?.sample ?: pool.standing())?.let {
            MinimizeResult.Unbounded(it, pool.reportedValueOf(it), direction = emptyList(), stats = stats)
        } ?: unfinished(TerminationReason.RepresentationDeclined)
        SmtDescentEnd.Unattained -> {
            provedLimit = descent.bound
            unfinished(TerminationReason.RepresentationDeclined)
        }
        SmtDescentEnd.Stopped ->
            unfinished(if (host.stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted)
    }

    // The verdict when no solution costs less than [bound], which takes an assignment of that cost to prove an optimum.
    private fun optimumAt(bound: BigFraction): MinimizeResult {
        val standing = standingCost()
        if (standing != null && standing <= bound) {
            return MinimizeResult.Unknown(TerminationReason.SearchExhausted, stats)
        }
        val own = best?.takeIf { it.cost <= bound } ?: return unfinished(TerminationReason.RepresentationDeclined)
        return MinimizeResult.Optimal(own.sample, pool.reportedValueOf(own.sample), stats)
    }

    private fun unfinished(reason: TerminationReason): MinimizeResult = MinimizeResult.Unknown(reason, stats)

    override fun close() {
        if (closed) return
        closed = true
        host.close()
    }
}
