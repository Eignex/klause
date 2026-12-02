package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.backtrack.PreparingMinimize
import com.eignex.klause.backtrack.SourceObjectiveScore
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.withLifetime
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.saturatedAdd

internal class DiffnOrientationRepair(
    private val source: BakedProblem,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val assumptions: Assumptions,
    private val lifetime: ExecutionControl,
    private val lpConfig: LpConfig,
    private val trace: ((SearchEvent) -> Unit)?,
) : AutoCloseable {
    private val plan = DiffnOrientationPlan.build(source)
    private var model: OrientationCalculation<BakedProblem>? = null
    private var search: PreparingMinimize? = null
    private var fragmentDebt = 0L
    private var retiredDebt = 0L
    private var center: Sample? = null
    private var scopeCalculation: OrientationCalculation<Assumptions>? = null
    private var tried = false
    private var candidate: Sample? = null
    private var verificationCredit = 0L
    private var verificationLimit = INITIAL_VERIFICATION_WORK
    private val checker = FinitePointCheck(source)
    private var declined = false
    private var workLeft = REPAIR_WORK
    private var firstTraceCenter: Sample? = null
    private var traceRetired = false
    private var traceGrants = 0
    private var traceStages = 0
    private var traceAdoptions = 0
    var nodes = 0L
        private set

    fun pending(incumbent: Sample): Boolean = retiredDebt > 0L ||
        (workLeft > 0L && !declined && (center !== incumbent || candidate != null || !tried))

    fun advance(incumbent: Sample, stop: ExecutionControl, work: Long): Sample? {
        if (!pending(incumbent) || stop()) return null
        val repaid = minOf(work, retiredDebt)
        retiredDebt -= repaid
        val offer = minOf(work - repaid, workLeft)
        if (offer == 0L || declined) return null
        val grant = OrientationGrant(offer, stop)
        val reportGrant = !traceRetired && trace != null && traceGrants++ < 16
        if (reportGrant) observe("grant") {
            "center=${objective.evaluateExact(incumbent)} offered=$work repaid=$repaid granted=$offer " +
                "left=$workLeft sharedSpent=${params.nodeBudget?.spent}"
        }
        return try {
            advance(incumbent, grant)
        } finally {
            workLeft = (workLeft - grant.spent).coerceAtLeast(0L)
            if (reportGrant) observe("debited") { "spent=${grant.spent} unspent=${grant.remaining} left=$workLeft nodes=$nodes" }
            if (workLeft == 0L) retireTrace("orientation-budget")
            if (workLeft == 0L) close()
        }
    }

    private fun advance(incumbent: Sample, grant: OrientationGrant): Sample? {
        val beforePlan = grant.spent
        val pendingPlan = !plan.completed
        val prepared = plan.advance(grant)
        if (pendingPlan) observe("plan") {
            "spent=${grant.spent - beforePlan} ready=${prepared != null} complete=${plan.completed}"
        }
        if (prepared == null) {
            if (plan.completed) retireTrace("no-order-plan")
            if (plan.completed) close()
            return null
        }
        if (center !== incumbent) {
            if (firstTraceCenter != null) retireTrace("center-replaced")
            center?.let { previous ->
                observe("scope-replaced") {
                    "center=${objective.evaluateExact(previous)} ready=${scopeCalculation?.result != null}"
                }
            }
            closeFragment()
            val repaid = minOf(grant.remaining, retiredDebt)
            retiredDebt -= repaid
            grant.repay(repaid)
            center = incumbent
            val scopeObserver = if (trace != null && firstTraceCenter == null && !traceRetired) {
                observe("scope-start") { "exact=${objective.evaluateExact(incumbent)}" }
                fun(rows: String) {
                    firstTraceCenter = incumbent
                    trace.invoke(SearchEvent.HeldOrderTrace("center", "exact=${objective.evaluateExact(incumbent)}"))
                    trace.invoke(SearchEvent.HeldOrderTrace("rows", rows))
                }
            } else null
            scopeCalculation = prepared.scope(incumbent, scopeObserver)
            tried = false
            clearCandidate()
        }
        candidate?.let { return check(it, grant) }
        if (tried) return null
        val scope = checkNotNull(scopeCalculation)
        val beforeScope = grant.spent
        val pendingScope = !scope.completed
        val held = scope.advance(grant)
        if (pendingScope) observe("scope") {
            "spent=${grant.spent - beforeScope} pins=${held?.boolKeys?.size ?: 0} complete=${scope.completed}"
        }
        if (held == null) {
            tried = scope.completed
            return null
        }
        val engine = search ?: open(prepared, held, incumbent, grant) ?: return null
        if (grant.remaining == 0L || grant.stop()) return null
        val before = engine.stats.search.nodes.sum
        val workBefore = engine.work
        var sample: Sample? = null
        val offer = grant.remaining
        val preparing = engine.preparationPending
        val result = engine.runSlice(grant.stop, Long.MAX_VALUE, offer) { sample = it.sample }
        val repaid = engine.repaidWork.coerceIn(0L, offer)
        val work = (engine.work - workBefore).coerceAtLeast(0L)
        grant.repay(repaid)
        grant.account(work)
        fragmentDebt = saturatedAdd(
            (fragmentDebt - repaid).coerceAtLeast(0L), (work - (offer - repaid)).coerceAtLeast(0L),
        )
        val nodeDelta = (engine.stats.search.nodes.sum - before).toLong()
        nodes += nodeDelta
        observe("slice") {
            val terminal = when (result) {
                null -> "paused"
                is MinimizeResult.BestFound -> "best-found:${result.reason}"
                is MinimizeResult.Unknown -> "unknown:${result.reason}"
                is MinimizeResult.Infeasible -> "infeasible"
                is MinimizeResult.Optimal -> "optimal"
                is MinimizeResult.Unbounded -> "unbounded"
            }
            "offered=$offer repaid=$repaid work=$work nodes=$nodeDelta " +
                "preparingBefore=$preparing preparingAfter=${engine.preparationPending} terminal=$terminal"
        }
        if (result != null) {
            closeFragment()
            tried = true
            scopeCalculation = null
            sample = result.assignment ?: sample
        }
        sample?.let { point ->
            val projected = Sample(BooleanArray(source.numBoolVars) { point.boolValue(it) }, point.ints)
            if (objective.evaluateExact(projected) < objective.evaluateExact(incumbent)) {
                observe("discovery") { "exact=${objective.evaluateExact(projected)}" }
                candidate = projected
                return check(projected, grant)
            }
        }
        return null
    }

    private fun check(sample: Sample, grant: OrientationGrant): Sample? {
        // A point check owns one disposable propagation state. Fund it across slices before opening it.
        val reserved = minOf(grant.remaining, verificationLimit - verificationCredit)
        grant.account(reserved)
        verificationCredit += reserved
        if (verificationCredit != verificationLimit || grant.stop()) return null
        var propagation: (() -> Long)? = null
        var observedWork = 0L
        val propagationLimit = verificationLimit - 1L
        val stop = grant.stop or ExecutionControl {
            (propagation?.invoke() ?: 0L) / PROPAGATION_WORK_PER_NODE >= propagationLimit
        }
        val checked = checker.check(Candidate(sample, Unit), stop, assumptions,
            onPropagationWork = { propagation = it },
            onWork = { observedWork = it / PROPAGATION_WORK_PER_NODE })
        observe("check") {
            "exact=${objective.evaluateExact(sample)} accepted=${checked is Verification.Accepted} " +
                "indeterminate=${checked is Verification.Indeterminate} work=$observedWork"
        }
        val overspend = (observedWork - propagationLimit).coerceAtLeast(0L)
        retiredDebt = saturatedAdd(retiredDebt, (overspend - grant.remaining).coerceAtLeast(0L))
        grant.account(overspend)
        if (checked is Verification.Indeterminate && stop()) {
            if (observedWork >= propagationLimit) {
                verificationLimit *= 2L
                verificationCredit = 0L
            } else {
                verificationCredit -= observedWork + 1L
            }
            return null
        }
        clearCandidate()
        return sample.takeIf { checked is Verification.Accepted }
    }

    private fun clearCandidate() {
        candidate = null
        verificationCredit = 0L
        verificationLimit = INITIAL_VERIFICATION_WORK
    }

    private fun open(
        prepared: DiffnOrientationPlan,
        scope: Assumptions,
        incumbent: Sample,
        grant: OrientationGrant,
    ): PreparingMinimize? {
        val modelBuilder = model ?: prepared.extendedProblem().also { model = it }
        val beforeModel = grant.spent
        val pendingModel = !modelBuilder.completed
        val problem = modelBuilder.advance(grant)
        if (pendingModel) observe("model") { "spent=${grant.spent - beforeModel} ready=${problem != null}" }
        if (problem == null) return null
        if (!grant.take()) return null
        val cutoff = objective.evaluateExact(incumbent)
        observe("open") { "cutoff=$cutoff remaining=${grant.remaining}" }
        val bound = SourceObjectiveScore(cutoff.toDouble(), cutoff).pruningBound
        val repair = BacktrackPresets.conflictDriven(randomSeed = params.randomSeed)
        return PreparingMinimize(
            BacktrackSolver(problem), objective, repair.copy(
                assumptions = assumptions.mergedWith(scope),
                maxDecisions = FRAGMENT_DECISIONS,
                nodeBudget = params.nodeBudget,
                lpConfig = lpConfig,
                lpPlan = repair.lpPlan.copy(lbTreeSearch = true),
                objectiveBoundSupplier = { bound },
                cancellation = ExecutionControl.Never.withLifetime(lifetime),
            ),
            exactObjectiveBoundSupplier = { cutoff },
            priceInstallationWork = true,
        ).also { search = it }
    }

    private fun closeFragment() {
        val fragment = search
        search = null
        retiredDebt = saturatedAdd(retiredDebt, fragmentDebt)
        fragmentDebt = 0L
        fragment?.close()
    }

    override fun close() {
        retireTrace("handle-closed")
        declined = true
        center = null
        plan.clear()
        model = null
        scopeCalculation = null
        clearCandidate()
        closeFragment()
    }

    fun observeAdoption(sample: Sample) {
        if (trace != null && traceAdoptions++ < 16) {
            trace.invoke(SearchEvent.HeldOrderTrace("locally-adopted", "exact=${objective.evaluateExact(sample)}"))
        }
    }

    private inline fun observe(stage: String, detail: () -> String) {
        if (!traceRetired && trace != null && (stage == "retired" || traceStages++ < 64)) {
            trace.invoke(SearchEvent.HeldOrderTrace(stage, detail()))
        }
    }

    private fun retireTrace(reason: String) {
        observe("retired") {
            "reason=$reason nodes=$nodes fragmentOpen=${search != null} scopeReady=${scopeCalculation?.result != null} " +
                "terminal=$tried candidatePending=${candidate != null} left=$workLeft"
        }
        traceRetired = true
    }

    companion object {
        private const val REPAIR_WORK = 500_000L
        private const val INITIAL_VERIFICATION_WORK = 2L
        // An optional fragment stops independently of the unconditioned complete workers.
        private const val FRAGMENT_DECISIONS = 20_000L
    }
}
