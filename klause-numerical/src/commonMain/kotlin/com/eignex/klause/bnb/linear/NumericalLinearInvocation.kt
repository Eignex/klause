package com.eignex.klause.bnb.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

// One tree search over a captured linear source, funded and stopped by its caller's parameters.
@InternalKlauseApi
class NumericalLinearInvocation(
    source: NumericalLinearModel,
    private val params: TheoryParams,
    private val funding: SourceLpFunding,
    solveContext: () -> LpFloatSolveContext,
    tolerance: OptimalityTolerance?,
    accept: (Sample, ExecutionControl) -> Boolean,
    checkRay: (Sample, List<BigFraction>, ExecutionControl) -> Boolean,
    private val onIncumbent: (Sample, BigFraction) -> Unit,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
) : AutoCloseable {
    private val started = TimeSource.Monotonic.markNow()
    private val stop: ExecutionControl = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val state = OpenTheorySolveState(params)
    private var leavesChecked = 0L
    private var budgetExhausted = false
    private val budget = SourceLpBudget(
        maxOperations = params.sourceLpOperations,
        solveContext = solveContext,
        onWork = state.smt::observeSourceLp,
        funding = funding,
        lpTuning = lpTuning,
    )
    val search = NumericalLinearSearch(source, budget, tolerance, accept, checkRay, ::publish, bnbTuning)
    private val adapter = NumericalLinearAdapter(search, stop, ::consumeNodeCheck)
    private val engine = BnbEngine(
        adapter,
        BnbConfig(
            integralityTolerance = lpIntegralityTolerance(budget.context.feasibilityTolerance),
            tuning = bnbTuning,
        ),
    )

    val stats: SolveStats
        get() {
            val tree = engine.stats
            val stages = tree.telemetry(search.rootCutRounds.toLong(), search.rootCutsAdded.toLong()) + mapOf(
                "numericalFrontierPending" to engine.tree.openCount.toLong(),
                "numericalFrontierPeakPending" to tree.peakOpenNodes,
                "numericalFundedWork" to funding.spent,
                "numericalFundedAllocation" to funding.allocated,
            )
            return SolveStats(
                run = SolveStats.EMPTY.run.copy(
                    backend = "numerical-linear",
                    wallMs = started.elapsedNow().inWholeMilliseconds,
                    timedOut = params.timeout(),
                ),
                smt = state.smt.snapshot().let { snapshot ->
                    snapshot.copy(
                        completeSearchStages = snapshot.completeSearchStages.orEmpty() +
                            adapter.observations() + stages,
                    )
                },
                openTheory = state.work.snapshot(),
                search = state.progress(null).copy(
                    nodes = SumResult(tree.nodesProcessed.toDouble()),
                    peakDepth = MaxResult(tree.maxDepth.toDouble()),
                    learning = stages,
                ),
            )
        }

    fun run(): TerminationReason {
        funding.grant(funding.remainingWork)
        val reason = when {
            stop() -> cancelledReason()
            funding.exhausted -> TerminationReason.BudgetExhausted
            else -> explore().let { if (stop()) cancelledReason() else it }
        }
        if (reason == TerminationReason.SearchExhausted) adapter.clearPendingLeaves()
        return reason
    }

    private fun explore(): TerminationReason {
        while (true) {
            val terminal = engine.runSlice(stop)
            return when {
                search.satisfactionComplete || search.unbounded != null ||
                    terminal is BnbTerminal.Infeasible || terminal is BnbTerminal.Unbounded ->
                    TerminationReason.SearchExhausted
                terminal is BnbTerminal.Optimal -> closed(terminal.exactDualBound, terminal.dualBound)
                terminal is BnbTerminal.ExhaustedByCutoff -> closed(terminal.exactDualBound, terminal.dualBound)
                terminal is BnbTerminal.Stopped -> incompleteReason(terminal.reason)
                stop() || funding.exhausted || budgetExhausted -> incompleteReason()
                else -> continue
            }
        }
    }

    private fun closed(exact: BigFraction?, bound: Double): TerminationReason {
        (exact ?: BigFraction.ofDouble(bound))?.let(search::recordBoundClosure)
        return TerminationReason.SearchExhausted
    }

    private fun consumeNodeCheck(): Boolean {
        if (leavesChecked >= params.maxLeaves || !state.work.theoryCheck() || state.remainingDecisions() <= 0L) {
            budgetExhausted = true
            return false
        }
        if (leavesChecked > 0L) state.decisionBudget.consume()
        leavesChecked++
        return true
    }

    private fun cancelledReason(): TerminationReason =
        if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled

    private fun incompleteReason(fallback: TerminationReason = TerminationReason.Unsupported): TerminationReason =
        when {
            stop() -> cancelledReason()
            funding.exhausted || budget.operationDenied || budgetExhausted ||
                !state.work.hasAllowance() || state.remainingDecisions() <= 0L -> TerminationReason.BudgetExhausted
            else -> search.stopReason ?: fallback
        }

    private fun publish(sample: Sample, exact: BigFraction) {
        engine.acceptIncumbent(exact.toDouble(), exact, sample)
        onIncumbent(sample, exact)
    }

    override fun close() = adapter.close()
}
