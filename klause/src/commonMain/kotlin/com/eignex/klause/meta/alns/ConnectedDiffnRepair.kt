package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.RepairSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.saturatedAdd

internal class ConnectedDiffnRepair(
    private val source: BacktrackSolver,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val lp: LpConfig,
) : AutoCloseable {
    class Step(val work: Long, val sample: Sample? = null, val axis: Int = 0, val blockSize: Int = 0)

    private var cancellation = ExecutionControl.Never
    // Track the child's debits independently of sibling workers on the containing allowance.
    private val decisions = params.nodeBudget?.trackedChild()
    // The active scope can outlive the caller's slice deadline, but its decisions still poll that slice.
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = cancellation() || params.nodeBudget?.exhausted() == true
        override fun deadline() = cancellation.deadline()
        override val accounting get() = cancellation.accounting
        override val admission get() = admissionFrom(cancellation)
        override val workScheduled get() = cancellation.workScheduled()
        override val stopPolling get() = cancellation.stopPolling
    }
    private var handle: RepairSearch? = null
    private var proposalCenter: Sample? = null
    private var proposals: Iterator<DiffnOrderScope?>? = null
    private var scope: DiffnOrderScope? = null
    private var scopeAssumptions: Assumptions? = null
    private var bound = false
    private var debt = 0L
    var installed = false
        private set
    var scopes = 0L
        private set
    var nodes = 0L
        private set
    var work = 0L
        private set
    var installWork = 0L
        private set
    var bindWork = 0L
        private set
    var lpWork = 0L
        private set

    fun advance(
        center: Sample,
        assumptions: Assumptions,
        control: ExecutionControl,
        offer: Long,
    ): Step {
        cancellation = control
        val grant = minOf(offer, params.nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
        val repaid = minOf(grant, debt)
        debt -= repaid
        var remaining = grant - repaid
        if (remaining == 0L || stop()) return Step(repaid)

        fun charge(cost: Long, native: Long = 0L) {
            work = saturatedAdd(work, cost)
            params.nodeBudget?.allowance?.spendWork((cost - native).coerceAtLeast(0L))
        }

        fun pay(cost: Long) {
            charge(cost)
            debt = saturatedAdd(debt, (cost - remaining).coerceAtLeast(0L))
            remaining = (remaining - cost).coerceAtLeast(0L)
        }
        if (!bound && proposalCenter !== center) {
            proposalCenter = center
            proposals = DiffnOrderScope.proposals(source.problem, objective, center)
            scope = null
            scopeAssumptions = null
        }
        if (scope == null) {
            val pending = checkNotNull(proposals)
            while (remaining > 0L && !stop() && pending.hasNext()) {
                scope = pending.next()
                remaining--
                charge(1L)
                if (scope != null) break
            }
        }
        val selected = scope ?: return Step(grant - remaining)
        if (remaining == 0L || stop()) return Step(grant - remaining)
        val search = handle ?: open().also { handle = it }

        if (!installed) {
            val before = search.work
            installed = search.prepare(this.stop, remaining)
            val cost = (search.work - before).coerceAtLeast(0L)
            installWork = saturatedAdd(installWork, cost)
            pay(cost)
        }
        if (!installed || remaining == 0L || stop()) return Step(grant - remaining)
        if (!bound) {
            val before = search.work
            val pins = scopeAssumptions ?: params.assumptions.mergedWith(assumptions).mergedWith(selected.pins)
                .also { scopeAssumptions = it }
            val complete = search.beginExact(pins, FRAGMENT_DECISIONS, objective.evaluateExact(center), stop, remaining)
            val cost = (search.work - before).coerceAtLeast(0L)
            bindWork = saturatedAdd(bindWork, cost)
            pay(cost)
            if (!complete) return Step(grant - remaining)
            bound = true
            scopes++
        }
        if (remaining == 0L || stop()) return Step(grant - remaining)
        val before = search.work
        val beforeNodes = search.stats.search.nodes.sum
        val beforeLp = search.lpWork
        val beforeDecisions = decisions?.spent ?: 0L
        val bounded = minOf(remaining, params.nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
        if (bounded == 0L) return Step(grant - remaining)
        val step = search.runSlice(this.stop, Long.MAX_VALUE, bounded)
        val measured = (search.work - before).coerceAtLeast(0L)
        val over = (measured - bounded).coerceAtLeast(0L)
        charge(measured, (decisions?.spent ?: 0L) - beforeDecisions)
        remaining -= measured - over
        debt = saturatedAdd(debt, over)
        nodes += (search.stats.search.nodes.sum - beforeNodes).toLong()
        lpWork = saturatedAdd(lpWork, search.lpWork - beforeLp)
        if (step.reason != null || step.sample != null) {
            bound = false
            scope = null
            scopeAssumptions = null
        }
        return Step(grant - remaining, step.sample, selected.axis, selected.size)
    }

    private fun open(): RepairSearch {
        val preset = BacktrackPresets.conflictDriven(randomSeed = params.randomSeed)
        val observedSource = params.onEvent?.let { emit ->
            BacktrackSolver(source.problem, source.lpSolveContext.copy(onQuery = { query ->
                emit(SearchEvent.ConnectedDiffnNumericalTrace(query.route.name, query.workLimit, query.retained))
            }))
        } ?: source
        return observedSource.openRepair(objective, preset.copy(
            lpConfig = lp,
            lpPlan = preset.lpPlan.copy(lbTreeSearch = true),
            nodeBudget = decisions,
            toleranceCheck = params.toleranceCheck,
            onEvent = params.onEvent,
        ), deferredPreparation = true)
    }

    override fun close() {
        handle?.close()
    }

    private companion object {
        const val FRAGMENT_DECISIONS = 20_000L
    }
}
