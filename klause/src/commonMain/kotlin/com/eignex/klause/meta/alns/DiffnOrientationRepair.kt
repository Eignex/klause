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
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.withLifetime
import com.eignex.klause.util.ExecutionControl

internal class DiffnOrientationRepair(
    private val source: BakedProblem,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val assumptions: Assumptions,
    private val lifetime: ExecutionControl,
    private val lpConfig: LpConfig,
) : AutoCloseable {
    private val plan = DiffnOrientationPlan.build(source)
    private var model: OrientationCalculation<BakedProblem>? = null
    private var search: PreparingMinimize? = null
    private var center: Sample? = null
    private var neighborhood: OrientationCalculation<DiffnOrientationPlan.Neighborhood>? = null
    private var scopeCalculation: OrientationCalculation<Assumptions>? = null
    private var next = 0
    private var candidate: Sample? = null
    private val checker = FinitePointCheck(source)
    private var declined = false
    private var workLeft = REPAIR_WORK
    var nodes = 0L
        private set

    fun pending(incumbent: Sample): Boolean = workLeft > 0L && !declined &&
        (center !== incumbent || candidate != null || neighborhood?.completed == false || next < (neighborhood?.result?.replacements?.size ?: 0))

    fun advance(incumbent: Sample, stop: ExecutionControl, work: Long): Sample? {
        if (!pending(incumbent) || stop()) return null
        val grant = OrientationGrant(minOf(work, workLeft), stop)
        return try {
            advance(incumbent, grant)
        } finally {
            workLeft -= grant.spent
            if (workLeft == 0L) closeFragment()
        }
    }

    private fun advance(incumbent: Sample, grant: OrientationGrant): Sample? {
        val prepared = plan.advance(grant)
        if (prepared == null) {
            if (plan.completed) declined = true
            return null
        }
        if (center !== incumbent) {
            closeFragment()
            center = incumbent
            neighborhood = prepared.neighborhood(incumbent)
            scopeCalculation = null
            next = 0
            candidate = null
        }
        candidate?.let { return check(it, grant) }
        val scopes = neighborhood?.advance(grant) ?: return null
        val replacement = scopes.replacements.getOrNull(next) ?: return null
        val engine = search ?: open(prepared, scopes, replacement, incumbent, grant) ?: return null
        if (grant.remaining == 0L || grant.stop()) return null
        val before = engine.stats.search.nodes.sum
        val workBefore = engine.work
        var sample: Sample? = null
        val result = engine.runSlice(grant.stop, Long.MAX_VALUE, grant.remaining) { sample = it.sample }
        grant.account(engine.work - workBefore)
        nodes += (engine.stats.search.nodes.sum - before).toLong()
        if (result != null) {
            closeFragment()
            next++
            scopeCalculation = null
            sample = result.assignment ?: sample
        }
        val point = sample ?: return null
        val projected = Sample(BooleanArray(source.numBoolVars) { point.boolValue(it) }, point.ints)
        if (objective.evaluateExact(projected) >= objective.evaluateExact(incumbent)) return null
        candidate = projected
        return check(projected, grant)
    }

    private fun check(sample: Sample, grant: OrientationGrant): Sample? {
        if (!grant.take()) return null
        var propagation: (() -> Long)? = null
        val stop = grant.stop or ExecutionControl {
            (propagation?.invoke() ?: 0L) / PROPAGATION_WORK_PER_NODE >= grant.remaining
        }
        val checked = checker.check(Candidate(sample, Unit), stop, assumptions,
            onPropagationWork = { propagation = it },
            onWork = { grant.account(it / PROPAGATION_WORK_PER_NODE) })
        if (checked is Verification.Indeterminate && stop()) return null
        candidate = null
        return sample.takeIf { checked is Verification.Accepted }
    }

    private fun open(
        prepared: DiffnOrientationPlan,
        scopes: DiffnOrientationPlan.Neighborhood,
        replacement: DiffnOrientationPlan.Replacement,
        incumbent: Sample,
        grant: OrientationGrant,
    ): PreparingMinimize? {
        val modelBuilder = model ?: prepared.extendedProblem().also { model = it }
        val problem = modelBuilder.advance(grant)
            ?: return null
        val scopeBuilder = scopeCalculation ?: scopes.scope(replacement).also { scopeCalculation = it }
        val scope = scopeBuilder.advance(grant) ?: return null
        if (!grant.take()) return null
        val cutoff = objective.evaluateExact(incumbent)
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
        ).also { search = it }
    }

    private fun closeFragment() {
        search?.close()
        search = null
    }

    override fun close() = closeFragment()

    companion object {
        private const val REPAIR_WORK = 500_000L
        // An optional fragment stops independently of the unconditioned complete workers.
        private const val FRAGMENT_DECISIONS = 20_000L
    }
}
