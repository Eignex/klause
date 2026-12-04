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
    private val trace: ((SearchEvent) -> Unit)? = null,
) : AutoCloseable {
    class Step(
        val work: Long,
        val sample: Sample? = null,
        val nodes: Long = 0L,
        val yieldedForPlacement: Boolean = false,
    )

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
    private var admission: Iterator<Boolean?>? = DiffnOrderScope.sharedRectangleAdmission(source.problem.factors)
    private var admitted = false
    private var proposalCenter: Sample? = null
    private var proposals: Iterator<Assumptions?>? = null
    private var placement = false
    private var hasPlacement = false
    private var scope: Assumptions? = null
    private var scopeAssumptions: Assumptions? = null
    private var bound = false
    var debt = 0L
        private set
    val rejected: Boolean get() = admission == null && !admitted
    val hasBoundScope: Boolean get() = bound
    private var installed = false
    var scopeAxis = -1
        private set
    var scopeOrigins = 0
        private set
    private var scopeNodes = 0L
    private var scopeNodesStarted = 0L
    private var scopeWorkStarted = 0L
    private var scopeLpStarted = 0L
    private var scopeSpanColumn = -1
    private var scopeNumber = 0
    private var proposalWork = 0L
    private var bindingWork = 0L
    private var bindingLpWork = 0L
    private var scopeGrant = 0L

    private inline fun observe(message: () -> String) {
        trace?.invoke(SearchEvent.ConnectedDiffnDiagnostic(message()))
    }

    private fun scopeDescription(): String =
        "scope=$scopeNumber axis=$scopeAxis rectangles=$scopeOrigins"

    fun advance(
        assumptions: Assumptions,
        control: ExecutionControl,
        offer: Long,
        placementContinuation: Boolean = false,
        acquireCenter: () -> Sample,
    ): Step {
        cancellation = control
        val grant = minOf(offer, params.nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
        val repaid = minOf(grant, debt)
        debt -= repaid
        var remaining = grant - repaid
        if (remaining == 0L || stop()) return Step(repaid)

        fun charge(cost: Long, native: Long = 0L) {
            params.nodeBudget?.allowance?.spendWork((cost - native).coerceAtLeast(0L))
        }

        fun pay(cost: Long) {
            charge(cost)
            debt = saturatedAdd(debt, (cost - remaining).coerceAtLeast(0L))
            remaining = (remaining - cost).coerceAtLeast(0L)
        }
        admission?.let { scan ->
            while (remaining > 0L && !stop() && scan.hasNext()) {
                val result = scan.next()
                remaining--
                charge(1L)
                if (result != null) {
                    admitted = result
                    admission = null
                    break
                }
            }
        }
        if (!admitted || remaining == 0L || stop()) return Step(grant - remaining)
        val center = acquireCenter()
        proposalCenter?.takeIf { bound && it !== center }?.let { previous ->
            observe {
                "connected Diffn newer center ${scopeDescription()} from=${objective.evaluateExact(previous)} " +
                    "to=${objective.evaluateExact(center)} nodes=$scopeNodes remaining=$remaining"
            }
        }
        if (!bound && (proposalCenter !== center || placementContinuation && !placement)) {
            proposalCenter = center
            placement = placementContinuation
            proposals = if (placementContinuation) sequence {
                scopeAxis = -1
                scopeOrigins = 0
                scopeSpanColumn = -1
                yieldAll(DiffnPlacementScope.proposal(source.problem, center))
                yieldAll(geometricProposals(center).asSequence())
            }.iterator() else geometricProposals(center)
            scope = null
            scopeAssumptions = null
            proposalWork = 0L
        }
        if (scope == null) {
            val before = remaining
            val pending = checkNotNull(proposals)
            while (remaining > 0L && !stop() && pending.hasNext()) {
                scope = pending.next()
                remaining--
                charge(1L)
                if (scope != null) break
            }
            proposalWork += before - remaining
            if (scope != null) {
                scopeNumber++
                bindingWork = 0L
                bindingLpWork = 0L
                observe {
                    val identity = "${center.ints.contentHashCode()}/${center.bools.contentHashCode()}"
                    "connected Diffn proposed ${scopeDescription()} center=${objective.evaluateExact(center)} " +
                        "coordinateHash=$identity proposalWork=$proposalWork offer=$offer grant=$grant " +
                        "repaid=$repaid remaining=$remaining selected=${scope?.intKeys?.joinToString(",")} " +
                        "selectedBools=${scope?.boolKeys?.joinToString(",")}"
                }
                proposalWork = 0L
            }
        }
        val selected = scope ?: return Step(grant - remaining)
        if (remaining == 0L || stop()) return Step(grant - remaining)
        val search = handle ?: open().also { handle = it }

        if (!installed) {
            val before = search.work
            installed = search.prepare(this.stop, remaining)
            pay((search.work - before).coerceAtLeast(0L))
            if (installed) observe {
                "connected Diffn prepared ${scopeDescription()} work=${search.work} " +
                    "lpOps=${search.diagnosticLpWork} remaining=$remaining"
            }
        }
        if (!installed || remaining == 0L || stop()) return Step(grant - remaining)
        if (!bound) {
            val before = search.work
            val beforeLp = search.diagnosticLpWork
            val pins = scopeAssumptions ?: params.assumptions.mergedWith(assumptions).mergedWith(selected)
                .also { scopeAssumptions = it }
            val complete = search.beginExact(pins, FRAGMENT_DECISIONS, objective.evaluateExact(center), stop, remaining)
            val spent = (search.work - before).coerceAtLeast(0L)
            bindingWork += spent
            bindingLpWork += search.diagnosticLpWork - beforeLp
            pay(spent)
            if (!complete) return Step(grant - remaining)
            bound = true
            scopeNodes = 0L
            scopeNodesStarted = search.stats.search.nodes.sum.toLong()
            scopeWorkStarted = search.work
            scopeLpStarted = search.diagnosticLpWork
            scopeGrant = 0L
            observe {
                val fixed = pins.intKeys.indices.joinToString(",") { i ->
                    "${pins.intKeys[i]}:${pins.intValues[i]}"
                }
                val maxima = pins.deductions.intMaxKeys.indices.joinToString(",") { i ->
                    "${pins.deductions.intMaxKeys[i]}:${pins.deductions.intMaxValues[i]}"
                }
                "connected Diffn bound ${scopeDescription()} center=${objective.evaluateExact(center)} " +
                    "pins=${pins.numInts} boolPins=${pins.numBools} fixed=$fixed maxima=$maxima bindWork=$bindingWork " +
                    "bindLpOps=$bindingLpWork grant=$grant remaining=$remaining " +
                    "spanColumn=$scopeSpanColumn span=${scopeSpan(center)}"
            }
        }
        if (remaining == 0L || stop()) return Step(grant - remaining)
        val before = search.work
        val beforeStats = search.stats
        val beforeDecisions = decisions?.spent ?: 0L
        val bounded = minOf(remaining, params.nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
        if (bounded == 0L) return Step(grant - remaining)
        val firstSlice = scopeGrant == 0L
        scopeGrant += bounded
        val step = when {
            hasPlacement && !placement -> search.runSliceUntilIncumbent(this.stop, Long.MAX_VALUE, bounded)
            placement && selected.numBools > 0 && selected.numInts == 0 ->
                search.runSliceWithTighterLp(this.stop, Long.MAX_VALUE, bounded)
            else -> search.runSlice(this.stop, Long.MAX_VALUE, bounded)
        }
        val measured = (search.work - before).coerceAtLeast(0L)
        val over = (measured - bounded).coerceAtLeast(0L)
        charge(measured, (decisions?.spent ?: 0L) - beforeDecisions)
        remaining -= measured - over
        debt = saturatedAdd(debt, over)
        val afterStats = search.stats
        val nodes = (afterStats.search.nodes.sum - beforeStats.search.nodes.sum).toLong()
        val nodeLpPasses = (afterStats.lp.nodePasses.sum - beforeStats.lp.nodePasses.sum).toLong()
        if (firstSlice || (scopeNodes == 0L && nodes > 0L)) {
            observe {
                "connected Diffn slice ${scopeDescription()} first=$firstSlice grant=$bounded work=$measured " +
                    "lpOps=${search.diagnosticLpWork - scopeLpStarted} nodeLpPasses=$nodeLpPasses nodes=$nodes debt=$debt"
            }
        }
        scopeNodes += nodes
        if (step.reason != null || step.sample != null) {
            observe {
                "connected Diffn retired ${scopeDescription()} work=${search.work - scopeWorkStarted} " +
                    "lpOps=${search.diagnosticLpWork - scopeLpStarted} grantOffered=$scopeGrant " +
                    "nodes=$scopeNodes reason=${step.reason} score=${step.sample?.let(objective::evaluateExact)} " +
                    "yieldedAtIncumbent=${step.yieldedAtIncumbent} placement=$placement remaining=$remaining"
            }
            bound = false
            scope = null
            scopeAssumptions = null
        }
        return Step(grant - remaining, step.sample, nodes, step.yieldedAtIncumbent)
    }

    private fun geometricProposals(center: Sample): Iterator<Assumptions?> =
        DiffnOrderScope.proposals(source.problem, objective, center, preparePlacement = { hasPlacement = true },
            pathTrace = { message -> observe { "$message upcomingScope=${scopeNumber + 1}" } },
        ) { axis, origins, spanColumn ->
            scopeAxis = axis
            scopeOrigins = origins
            scopeSpanColumn = spanColumn
        }

    private fun scopeSpan(sample: Sample): Long? =
        if (scopeSpanColumn < 0) null else sample.intValue(scopeSpanColumn)

    private fun open(): RepairSearch {
        val preset = BacktrackPresets.conflictDriven(randomSeed = params.randomSeed)
        return source.openRepair(objective, preset.copy(
            lpConfig = lp,
            nodeBudget = decisions,
            toleranceCheck = params.toleranceCheck,
        ), deferredPreparation = true, onRepairIncumbent = trace?.let {
            { sample, work, nodes ->
                observe {
                    "connected Diffn inner incumbent ${objective.evaluateExact(sample)} ${scopeDescription()} " +
                        "work=${work - scopeWorkStarted} nodes=${nodes - scopeNodesStarted} span=${scopeSpan(sample)}"
                }
            }
        })
    }

    override fun close() {
        handle?.takeIf { bound }?.let { search ->
            observe {
                "connected Diffn closed while bound ${scopeDescription()} work=${search.work - scopeWorkStarted} " +
                    "lpOps=${search.diagnosticLpWork - scopeLpStarted} grantOffered=$scopeGrant nodes=$scopeNodes"
            }
        }
        handle?.close()
    }

    private companion object {
        const val FRAGMENT_DECISIONS = 20_000L
    }
}
