package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.componentReuseInspection
import com.eignex.klause.lp.bounding.componentReusePreparationWork
import com.eignex.klause.lp.bounding.numericalComponentAdmission
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.CheckedLongOverflowException

internal class PumpComponentOwner(private val engine: LpEngine) : AutoCloseable {
    internal class Source(val declared: Array<IntDomain>, val baked: Array<IntDomain>?)

    internal class ObjectiveEdit(
        val relaxation: LpRelaxation,
        val objective: ExactLpObjective,
        val ownerIdentity: Any,
    )

    private class Session(val source: Source, val base: LpRelaxation, val solver: LpScopedSolver)

    private val baked = engine.problem as? BakedProblem
    private var session: Session? = null
    private var retired = false
    private var bestFixed = -1

    // The first immutable layout comes from the ordinary private root session. A subsequent objective changes
    // only costs while the same problem still supplies every root domain.
    fun captureSource(token: ExecutionControl): Source? {
        if (retired || session != null || token()) return null
        val count = engine.problem.numIntVars
        val work = count.toLong() * if (baked == null) 1L else 2L
        if (!engine.rootGuidanceFits(8L * work) || !canSpend(work)) return null
        engine.noteNodeOverhead(work)
        val stride = PollStride()
        val declared = Array(count) { variable ->
            if (stride.due() && token()) return null
            engine.problem.rootDomainOf(variable)
        }
        val propagated = baked?.let { problem ->
            Array(count) { variable ->
                if (stride.due() && token()) return null
                problem.rootIntDomain(variable)
            }
        }
        return Source(declared, propagated).takeUnless { token() }
    }

    private val Source.matchWork: Long get() = declared.size.toLong() + (baked?.size ?: 0)

    private fun sourceDecline(source: Source, token: ExecutionControl): String? = when {
        token() -> "CANCELLED"
        !canSpend(source.matchWork) -> "SOURCE_FUNDING"
        source.matches(token) -> null
        token() -> "CANCELLED"
        else -> "SOURCE_CHANGED"
    }

    private fun Source.matches(token: ExecutionControl): Boolean {
        engine.noteNodeOverhead(matchWork)
        val stride = PollStride()
        for (variable in declared.indices) {
            if ((stride.due() && token()) || declared[variable] !== engine.problem.rootDomainOf(variable) ||
                baked?.get(variable) !== this@PumpComponentOwner.baked?.rootIntDomain(variable)
            ) return false
        }
        return !token()
    }

    fun solveFirst(relaxation: LpRelaxation, source: Source, token: ExecutionControl): FloatLpResult? {
        val model = relaxation.model
        val inputWork = model.numVars.toLong() + model.csc.rowIdx.size + model.m
        val bytes = 64L * model.numVars + 24L * model.csc.rowIdx.size + 32L * source.declared.size +
            8L * (source.baked?.size ?: 0) + 128L
        if (model.exactState != null || model.doubleView != null || !engine.rootGuidanceFits(bytes) ||
            componentReuseInspection(model.n, model.m, model.csc.rowIdx.size) != null ||
            model.probeClampedLo.any { it } || model.probeClampedHi.any { it }
        ) return decline("SOURCE_LAYOUT")
        sourceDecline(source, token)?.let { return decline(it) }
        val allowance = preparationAllowance()
        if (inputWork >= allowance || !canSpend(inputWork)) return decline("SOURCE_FUNDING")
        engine.noteNodeOverhead(inputWork)
        val exact = model.authoritativeModel(token) ?: return decline("SOURCE_AUTHORITY")
        val solver = LpScopedSolver(
            LpExactState(exact), token, engine.solveContext, pricing = engine.pricingOptions, componentSplit = true,
            componentAdmission = engine.numericalComponentAdmission, monolithicPreparationWork = 1L,
            workLimit = allowance - inputWork,
        )
        var published = false
        try {
            val ready = reportPreparation(solver) {
                solver.prepare(token, (allowance - inputWork).coerceAtMost(preparationAllowance())) &&
                    solver.componentOwnerIdentity != null
            }
            if (!ready) return decline("PREPARATION")
            val result = solve(solver, model, token) ?: return decline("FIRST_QUERY")
            sourceDecline(source, token)?.let { return decline(it) }
            session = Session(source, relaxation.withModel(model, sources = relaxation.sourceMap), solver)
            published = true
            return result
        } finally {
            if (!published) solver.close()
        }
    }

    fun rebind(objective: LinearObjective, token: ExecutionControl): ObjectiveEdit? {
        val current = session ?: return null
        sourceDecline(current.source, token)?.let { return decline(it) }
        val base = current.base
        val work = 3L * base.model.n + base.model.m + objective.intCoefficientValues.size + 1L
        if (objective.constant != 0L || objective.realCoefficientValues.isNotEmpty() ||
            objective.boolWeightValues.isNotEmpty() || !canSpend(work)
        ) {
            decline("OBJECTIVE_LAYOUT")
            return null
        }
        engine.noteNodeOverhead(work)
        val stride = PollStride()
        for (variable in objective.intCoefficientValues.indices) {
            if (stride.due() && token()) return null
            if (objective.intCoefficientValues[variable] != 0L && base.intColOf.getOrElse(variable) { -1 } < 0) {
                decline("OBJECTIVE_LAYOUT")
                return null
            }
        }
        val coefficients = LongArray(base.model.n) { column ->
            if (stride.due() && token()) return null
            val variable = base.colVarId[column]
            if (variable >= 0 && base.intColOf[variable] == column) {
                objective.intCoefficientValues.getOrElse(variable) { 0L }
            } else 0L
        }
        val revised = try {
            base.model.withRowObjective(IntArray(base.model.n) { it }, coefficients)
        } catch (_: CheckedLongOverflowException) {
            decline("OBJECTIVE_WIDTH")
            return null
        }
        if (token()) return null
        val exact = ExactLpObjective(
            List(revised.numVars) {
                if (stride.due() && token()) return null
                ExactLpNumber.of(revised.cost[it])
            },
            ExactLpNumber.of(revised.objConstant),
            sense = revised.sense,
        )
        val relaxation = base.withModel(revised, sources = base.sourceMap, objectiveConstant = 0L)
        engine.sink.lp.observePrimalPhase("PRIMAL_LP_COMPONENT_LAYOUT", "REUSED", 0L, work)
        return ObjectiveEdit(relaxation, exact, current)
    }

    fun continueAfterFailedPinning(pinning: PropagationSession, token: ExecutionControl): Boolean {
        val current = session ?: return true
        if (token()) return false
        val variables = engine.problem.numIntVars
        if (!canSpend(variables.toLong())) return true
        val stride = PollStride()
        var fixed = 0
        var inspected = 0L
        var charged = 0L
        try {
            for (variable in 0 until variables) {
                if (stride.due()) {
                    engine.noteNodeOverhead(inspected - charged)
                    charged = inspected
                    if (token()) return false
                }
                val domain = pinning.intDomain(variable)
                if (domain.min == domain.max) fixed++
                inspected++
            }
        } finally {
            engine.noteNodeOverhead(inspected - charged)
        }
        if (token()) return false
        // Measure the completed native fixpoint, including implied pins and excluding rolled-back probes.
        if (fixed > bestFixed) {
            bestFixed = fixed
            return true
        }
        sourceDecline(current.source, token)?.let {
            decline(it)
            return it != "CANCELLED"
        }
        engine.sink.lp.observePrimalPhase("PRIMAL_PUMP_PROGRESS", "STALLED", 0L, inspected)
        return false
    }

    fun solveRebound(edit: ObjectiveEdit, token: ExecutionControl): FloatLpResult? {
        val current = session ?: return null
        if (edit.ownerIdentity !== current || token()) return decline("OBJECTIVE_SOURCE")
        val work = preparationAllowance()
        if (work <= 1L) return decline("OBJECTIVE_FUNDING")
        val ready = reportPreparation(current.solver) {
            // Cumulative preparation is also bounded by the work the root can offer this edit.
            current.solver.restrictPreparation(LpCertificationGrant(work, STORAGE_BYTES))
            current.solver.replaceObjective(edit.objective, token) && current.solver.componentOwnerIdentity != null
        }
        if (!ready) return decline("OBJECTIVE_ADOPTION")
        return solve(current.solver, edit.relaxation.model, token) ?: decline("REBOUND_QUERY")
    }

    private fun solve(solver: LpScopedSolver, model: LpModel, token: ExecutionControl): FloatLpResult? {
        // Keep an equal share available for the ordinary query if the optional component query declines.
        val offer = engine.rootPumpRemainingWork()?.div(2)
        if (token() || engine.lpWorkAllowanceSpent() || offer == 0L) return null
        engine.beginRootPointQuery(model)
        val result = try {
            solver.solveFloat(token = token, allowance = LpFloatAllowance(offer ?: 0L, 0))?.second
        } finally {
            engine.observeRootWork(solver.lastMetrics)
        }
        engine.endRootPointQuery(model, result)
        engine.sink.lp.observePrimalPhase("PRIMAL_LP_COMPONENT",
            if (result?.optimal == true) "OPTIMAL" else solver.lastFloatTermination?.name ?: "DECLINED", 0L)
        return result?.takeIf { it.optimal && !token() }
    }

    private inline fun <T> reportPreparation(solver: LpScopedSolver, action: () -> T): T {
        val before = solver.metrics.measuredPreparationWork
        return try {
            action()
        } finally {
            engine.noteNodeOverhead((solver.metrics.measuredPreparationWork - before).coerceAtLeast(0L))
        }
    }

    private fun preparationAllowance(): Long =
        componentReusePreparationWork(engine.rootPumpRemainingWork()?.div(4))

    private fun canSpend(work: Long): Boolean =
        work <= preparationAllowance() && engine.rootPumpRemainingWork(work) != 0L

    private fun decline(reason: String): Nothing? {
        engine.sink.lp.observePrimalPhase("PRIMAL_LP_COMPONENT", reason, 0L)
        close()
        return null
    }

    override fun close() {
        retired = true
        val current = session
        session = null
        current?.solver?.close()
    }

    private companion object {
        const val STORAGE_BYTES = 16L * 1024 * 1024
    }
}
