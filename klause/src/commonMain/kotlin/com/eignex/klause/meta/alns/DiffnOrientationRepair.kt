package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.backtrack.PreparingMinimize
import com.eignex.klause.backtrack.SourceObjectiveScore
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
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
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.saturatedAdd

internal class DiffnOrientationRepair(
    private val source: BakedProblem,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val assumptions: Assumptions,
    private val lifetime: ExecutionControl,
    private val lpConfig: LpConfig,
) : AutoCloseable {
    private val plan = DiffnOrientationPlan.build(source)
    private var search: PreparingMinimize? = null
    private var fragmentDebt = 0L
    private var retiredDebt = 0L
    private var center: Sample? = null
    private val cutoffColumn = objective.intCoefficientValues.indices
        .singleOrNull { objective.intCoefficientValues[it] != 0L }
        ?.takeIf {
            it < source.numIntVars && objective.boolWeightValues.all { weight -> weight == 0L } &&
                objective.realCoefficientValues.all { weight -> weight == 0.0 }
        }
    private var cutoffRow: Linear? = null
    private var neighborhood: OrientationCalculation<DiffnOrientationPlan.Neighborhood>? = null
    private var scopeCalculation: OrientationCalculation<BakedProblem>? = null
    private var next = 0
    private var candidate: Sample? = null
    private var verificationCredit = 0L
    private var verificationLimit = INITIAL_VERIFICATION_WORK
    private val checker = FinitePointCheck(source)
    private var declined = false
    private var workLeft = REPAIR_WORK
    var nodes = 0L
        private set

    fun pending(incumbent: Sample): Boolean = retiredDebt > 0L ||
        (workLeft > 0L && !declined && (center !== incumbent || candidate != null ||
            neighborhood?.completed == false || next < (neighborhood?.result?.replacements?.size ?: 0)))

    fun advance(incumbent: Sample, stop: ExecutionControl, work: Long): Sample? {
        if (!pending(incumbent) || stop()) return null
        val repaid = minOf(work, retiredDebt)
        retiredDebt -= repaid
        val offer = minOf(work - repaid, workLeft)
        if (offer == 0L || declined) return null
        val grant = OrientationGrant(offer, stop)
        return try {
            advance(incumbent, grant)
        } finally {
            workLeft = (workLeft - grant.spent).coerceAtLeast(0L)
            if (workLeft == 0L) close()
        }
    }

    private fun advance(incumbent: Sample, grant: OrientationGrant): Sample? {
        val prepared = plan.advance(grant)
        if (prepared == null) {
            if (plan.completed) close()
            return null
        }
        if (center !== incumbent) {
            closeFragment()
            val repaid = minOf(grant.remaining, retiredDebt)
            retiredDebt -= repaid
            grant.repay(repaid)
            center = incumbent
            cutoffRow = singleColumnCutoff(incumbent)
            neighborhood = prepared.neighborhood(incumbent)
            scopeCalculation = null
            next = 0
            clearCandidate()
        }
        candidate?.let { return check(it, grant) }
        val scopes = neighborhood?.advance(grant) ?: return null
        while (grant.remaining > 0L && !grant.stop()) {
            val replacement = scopes.replacements.getOrNull(next) ?: return null
            val engine = search ?: open(prepared, scopes, replacement, incumbent, grant) ?: return null
            if (grant.remaining == 0L || grant.stop()) return null
            val before = engine.stats.search.nodes.sum
            val workBefore = engine.work
            var sample: Sample? = null
            val offer = grant.remaining
            val result = engine.runSlice(grant.stop, Long.MAX_VALUE, offer) { sample = it.sample }
            val repaid = engine.repaidWork.coerceIn(0L, offer)
            val work = (engine.work - workBefore).coerceAtLeast(0L)
            grant.repay(repaid)
            grant.account(work)
            fragmentDebt = saturatedAdd(
                (fragmentDebt - repaid).coerceAtLeast(0L), (work - (offer - repaid)).coerceAtLeast(0L),
            )
            nodes += (engine.stats.search.nodes.sum - before).toLong()
            if (result != null) {
                closeFragment()
                next++
                scopeCalculation = null
                sample = result.assignment ?: sample
            }
            sample?.let { point ->
                if (objective.evaluateExact(point) < objective.evaluateExact(incumbent)) {
                    candidate = point
                    return check(point, grant)
                }
            }
            if (result == null || retiredDebt > 0L) return null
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
        scopes: DiffnOrientationPlan.Neighborhood,
        replacement: DiffnOrientationPlan.Replacement,
        incumbent: Sample,
        grant: OrientationGrant,
    ): PreparingMinimize? {
        val scopeBuilder = scopeCalculation ?: prepared.extendedProblem(scopes, replacement, cutoffRow)
            .also { scopeCalculation = it }
        val problem = scopeBuilder.advance(grant)
        if (problem == null) {
            if (scopeBuilder.completed) close()
            return null
        }
        if (!grant.take()) return null
        val cutoff = objective.evaluateExact(incumbent)
        val bound = SourceObjectiveScore(cutoff.toDouble(), cutoff).pruningBound
        val repair = BacktrackPresets.conflictDriven(randomSeed = params.randomSeed)
        return PreparingMinimize(
            BacktrackSolver(problem), objective, repair.copy(
                assumptions = assumptions,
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

    private fun singleColumnCutoff(incumbent: Sample): Linear? {
        val column = cutoffColumn ?: return null
        val increasing = objective.intCoefficientValues[column] > 0L
        val limit = addExactOrNull(incumbent.intValue(column), if (increasing) -1L else 1L) ?: return null
        val op = if (increasing) LinearOp.LE else LinearOp.GE
        return Linear(longArrayOf(1L), intArrayOf(column), op, limit)
    }

    private fun closeFragment() {
        val fragment = search
        search = null
        retiredDebt = saturatedAdd(retiredDebt, fragmentDebt)
        fragmentDebt = 0L
        fragment?.close()
    }

    override fun close() {
        declined = true
        center = null
        cutoffRow = null
        plan.clear()
        neighborhood = null
        scopeCalculation = null
        clearCandidate()
        closeFragment()
    }

    companion object {
        private const val REPAIR_WORK = 500_000L
        private const val INITIAL_VERIFICATION_WORK = 2L
        // An optional fragment stops independently of the unconditioned complete workers.
        private const val FRAGMENT_DECISIONS = 20_000L
    }
}
