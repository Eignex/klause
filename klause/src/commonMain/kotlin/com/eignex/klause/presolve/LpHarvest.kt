package com.eignex.klause.presolve

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.ShavedBound
import com.eignex.klause.lp.bounding.impliedEqualities
import com.eignex.klause.lp.bounding.redundantConstraintReductions
import com.eignex.klause.lp.bounding.rootInfeasible
import com.eignex.klause.lp.bounding.rootLpBoundsNoBake
import com.eignex.klause.lp.bounding.rootLpInfeasibleNoBake
import com.eignex.klause.lp.bounding.rootRelaxationSize
import com.eignex.klause.lp.bounding.shaveObjectiveLb
import com.eignex.klause.lp.bounding.shaveVariableBounds
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.LpHarvestReport
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl

/** [lpHarvestReporting]'s transformed [problem] paired with its report and LP telemetry. */
class LpHarvestResult(
    /** Problem after the root harvest's sound reductions. */
    val problem: BakedProblem,
    /** Reductions the root harvest contributed. */
    val report: LpHarvestReport,
    /** LP work spent by the root harvest, including a no-op harvest. */
    val stats: LpStats = LpStats(),
)

internal class LpRootInfeasibleResult(val infeasible: Boolean, val stats: LpStats)

// Whether the root LP relaxation is infeasible over the declared domains, built without the O(domain span)
// bake fixpoint, so a wide infeasible model can skip the root bake.
internal fun lpRootInfeasibleReporting(
    problem: Problem,
    objective: LinearObjective,
    plan: LpPlan,
    cancellation: ExecutionControl = ExecutionControl.Never,
    randomSeed: Long? = null,
    projections: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
    numericalLp: Boolean = false,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): LpRootInfeasibleResult {
    val sink = SolveStatsSink(backend = "lp-root-feasibility", lpProbeRoute = LpRoute.ROOT)
    val params = LpParams(
        lpPlan = plan,
        cancellation = cancellation,
        randomSeed = randomSeed,
    ).withTuning(lpTuning)
    val infeasible = onRootEngine(problem, objective, params, sink, numericalLp, projections) { engine ->
        engine.rootLpInfeasibleNoBake(cancellation)
    } ?: false
    return LpRootInfeasibleResult(infeasible, sink.snapshot().lp)
}

// Runs [body] on an engine for the root relaxation of [problem] once it is prepared. Null when cancelled first.
private inline fun <T : Any> onRootEngine(
    problem: Problem,
    objective: LinearObjective,
    params: LpParams,
    sink: SolveStatsSink,
    numericalLp: Boolean,
    projections: PreparedFactorProjections?,
    eagerSourcePreparation: Boolean = false,
    body: (LpEngine) -> T,
): T? {
    val cancellation = params.cancellation
    if (cancellation()) return null
    return LpEngine(
        problem,
        objective,
        params,
        sink,
        LpSolveContext.forProblem(problem, numericalLp, tuning = params.tuning.engine),
        deferred = true,
        projections = projections,
        eagerSourcePreparation = eagerSourcePreparation,
    ).use { engine ->
        val prep = engine.preparation()
        while (prep.hasNext()) {
            cancellation.charge(1L)
            if (cancellation()) return null
            prep.next()
        }
        if (cancellation()) null else body(engine)
    }
}

internal class LpRootBoundsResult(val problem: Problem, val stats: LpStats)

// `problem` with integer domains tightened by `LpEngine.rootLpBoundsNoBake`, so the O(span) root bake of a wide
// model starts from collapsed domains. Preserves the solution set; `problem` itself when nothing tightens.
internal fun lpRootBoundsReporting(
    problem: Problem,
    objective: LinearObjective,
    plan: LpPlan,
    cancellation: ExecutionControl = ExecutionControl.Never,
    randomSeed: Long? = null,
    minimumSpan: Long = 0L,
    projections: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
    numericalLp: Boolean = false,
    maxFruitlessColumns: Int = Int.MAX_VALUE,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): LpRootBoundsResult {
    val sink = SolveStatsSink(backend = "lp-obbt", lpProbeRoute = LpRoute.ROOT)
    val params = LpParams(
        lpPlan = plan,
        cancellation = cancellation,
        randomSeed = randomSeed,
    ).withTuning(lpTuning)
    val shaved = onRootEngine(problem, objective, params, sink, numericalLp, projections) { engine ->
        engine.rootLpBoundsNoBake(cancellation, minimumSpan, maxFruitlessColumns)
    }.orEmpty()
    val stats = sink.snapshot().lp
    if (shaved.isEmpty()) return LpRootBoundsResult(problem, stats)
    val domains = problem.finiteIntDomains()
    val bounds = problem.intBounds.tightening()
    for (sb in shaved) {
        val variable = sb.varId
        val domain = domains[variable].narrowedTo(sb.lo, sb.hi) ?: return LpRootBoundsResult(problem, stats)
        domains[variable] = domain
        if (problem.intBounds.hasLower(variable)) bounds.atLeast(variable, domain.min)
        if (problem.intBounds.hasUpper(variable)) bounds.atMost(variable, domain.max)
    }
    return LpRootBoundsResult(
        Problem(
            settings = problem.settings,
            semantics = problem.semantics,
            numBoolVars = problem.numBoolVars,
            numIntVars = problem.numIntVars,
            intDomains = domains,
            factors = problem.factors,
            impliedFactorMask = problem.impliedFactorMask,
            hasSymmetryBreaking = problem.hasSymmetryBreaking,
            numRealVars = problem.numRealVars,
            realLower = problem.realLower,
            realUpper = problem.realUpper,
            // See PresolveShared.rebuildProblem: the open-side marks address a namespace presolve keeps.
            packedOpenIntLo = problem.intBounds.openLowerBits,
            packedOpenIntHi = problem.intBounds.openUpperBits,
            modelBounds = bounds.build() ?: problem.intBounds,
        ),
        stats,
    )
}

/**
 * Fold the LP relaxation's proven reductions into [problem] permanently, sharing one root-LP build:
 *  - a certified-infeasible root relaxation turns [problem] into a proven contradiction;
 *  - [LpEngine.shaveVariableBounds] proves integer bounds tighter than declared;
 *  - [LpEngine.shaveObjectiveLb] proves a lower bound on a single ascending objective variable;
 *  - [LpEngine.redundantConstraintReductions] drops or narrows redundant rows and
 *    [LpEngine.impliedEqualities] appends implied equalities.
 *
 * As a `Problem -> Problem` transform, the tightened domains reach every backend and later presolve passes.
 * Every shaved bound is backed by an infeasibility proof, so only values no solution can take are removed.
 *
 * Reduced-cost fixing is not harvested: it is valid only relative to an incumbent, and a transform has no
 * channel to retain that incumbent, so folding it in could discard the optimum itself.
 *
 * Probes beyond root infeasibility need variable or objective shaving enabled and a relaxation within
 * the harvest relaxation cost cap; otherwise the result carries [problem] unchanged.
 * The report covers the harvest's own effect, isolated from the surrounding passes.
 */
fun lpHarvestReporting(
    problem: BakedProblem,
    objective: LinearObjective,
    plan: LpPlan,
    bakeConfig: BakeConfig = BakeConfig.NONE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    randomSeed: Long? = null,
    numericalLp: Boolean = false,
): LpHarvestResult = lpHarvestInternal(
    problem, objective, plan, bakeConfig, cancellation, randomSeed, numericalLp,
)

internal fun lpHarvestInternal(
    problem: BakedProblem,
    objective: LinearObjective,
    plan: LpPlan,
    bakeConfig: BakeConfig = BakeConfig.NONE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    randomSeed: Long? = null,
    numericalLp: Boolean = false,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): LpHarvestResult {
    // The token must reach the simplex itself, not just the probe loops: one phase-1 on a large relaxation
    // runs far past the presolve budget, and the engine polls only the cancellation `LpParams` hands it.
    val sink = SolveStatsSink(backend = "lp-harvest", lpProbeRoute = LpRoute.ROOT)
    fun unchanged(report: LpHarvestReport = LpHarvestReport()) = LpHarvestResult(problem, report, sink.snapshot().lp)
    val params = LpParams(
        lpPlan = plan,
        cancellation = cancellation,
        randomSeed = randomSeed,
    ).withTuning(lpTuning)
    return onRootEngine(
        problem, objective, params, sink, numericalLp, problem.factorProjections, eagerSourcePreparation = true,
    ) { engine ->
        if (engine.lpRelaxer == null) return unchanged()
        // A certified-infeasible root relaxation proves the whole problem has no solution; fold it in as an
        // explicit contradiction so the problem bakes Unsat and every backend short-circuits.
        if (engine.rootInfeasible(cancellation)) {
            return LpHarvestResult(
                RootBaker.provenInfeasible(problem, bakeConfig),
                LpHarvestReport(rootInfeasible = true),
                sink.snapshot().lp,
            )
        }
        if (cancellation() || (!plan.variableShaving && !plan.objectiveShaving)) return unchanged()

        // Each probe re-solves the relaxation, so on a large one the per-candidate cost would eat the search's
        // time budget.
        val size = engine.rootRelaxationSize()
        if (cancellation()) return unchanged()
        if (size != null && size.cost > lpTuning.bounding.lpHarvestMaxRelaxationCost) {
            return unchanged(
                LpHarvestReport(
                    relaxationCols = size.cols,
                    relaxationRows = size.rows,
                    relaxationNnz = size.nnz,
                    skipped = true,
                ),
            )
        }

        val shaved = if (plan.variableShaving) engine.shaveVariableBounds(cancellation) else emptyList()
        // The objective LB binds only a single ascending (minimised) objective variable; shaveObjectiveLb
        // returns null otherwise, so a maximise / multi-term objective harvests nothing here.
        val obj = if (plan.objectiveShaving) objective.singleIntObjective() else null
        val objLb = obj?.let { o ->
            engine.shaveObjectiveLb(o.varId, o.ascending, cancellation)?.let { lb -> o.varId to lb }
        }
        // Constraints the LP proves implied by the rest — dropped permanently (solution-set-preserving).
        val redundant = if (plan.variableShaving) engine.redundantConstraintReductions(cancellation) else null
        // Differences the LP proves pinned to a constant — added as `=` factors for the next presolve round's
        // affine elimination to fold out, shrinking the variable space (this transform only adds the factor).
        val equalities = if (plan.variableShaving) engine.impliedEqualities(cancellation) else emptyList()
        val redundantCount = redundant?.removedCount ?: 0
        if (shaved.isEmpty() && objLb == null && redundantCount == 0 && equalities.isEmpty()) {
            return unchanged()
        }
        val report = LpHarvestReport(
            boundsShaved = shaved.size,
            objectiveLbRaised = objLb != null,
            constraintsRemoved = redundantCount,
            equalitiesAdded = equalities.size,
            relaxationCols = size?.cols ?: 0,
            relaxationRows = size?.rows ?: 0,
            relaxationNnz = size?.nnz ?: 0,
        )

        val domains = applyHarvestedBounds(problem.rootIntDomains(), shaved, objLb)
            ?: return LpHarvestResult(
                RootBaker.provenInfeasible(problem, bakeConfig),
                LpHarvestReport(
                    rootInfeasible = true,
                    relaxationCols = size?.cols ?: 0,
                    relaxationRows = size?.rows ?: 0,
                    relaxationNnz = size?.nnz ?: 0,
                ),
                sink.snapshot().lp,
            )
        // Both keep the variable space, so no reconstruction is needed here.
        val factors = if (redundantCount == 0 && equalities.isEmpty()) {
            problem.factors.asList()
        } else {
            val dropped = redundant?.droppedIndices
            val replacements = redundant?.replacements.orEmpty()
            problem.factors.filterIndexed { idx, _ -> dropped?.contains(idx) != true } + replacements + equalities
        }
        val transformed = PresolveShared.rebuildProblem(
            problem,
            factors,
            domains,
            bakeConfig,
            seedDeductions = problem.rootDeductions,
            cancellation = cancellation,
        )
        LpHarvestResult(transformed, report, sink.snapshot().lp)
    } ?: unchanged()
}

// Null when a proven shaved interval or objective lower bound leaves no surviving domain value.
internal fun applyHarvestedBounds(
    domains: Array<IntDomain>,
    shaved: List<ShavedBound>,
    objLb: Pair<Int, Long>?,
): Array<IntDomain>? {
    for (sb in shaved) {
        domains[sb.varId] = domains[sb.varId].narrowedTo(sb.lo, sb.hi) ?: return null
    }
    objLb?.let { (varId, lb) ->
        val current = domains[varId]
        domains[varId] = current.narrowedTo(lb, current.max) ?: return null
    }
    return domains
}
