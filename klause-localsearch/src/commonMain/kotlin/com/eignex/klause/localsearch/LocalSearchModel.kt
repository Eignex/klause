package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.attachedFactorProjections
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl

/**
 * What local search needs from a model: its factors, the domain each integer column moves over, and the pins
 * root reasoning establishes.
 *
 * A finite model reaches local search through [of], which reads the root-propagated domains and deductions of a
 * [BakedProblem]. A model with an open integer side has no finite domain to bake and reaches it through [open]:
 * the columns move over windows of their declared ranges, nothing is pinned at the root, and nothing local search
 * concludes refutes the model.
 */
class LocalSearchModel private constructor(
    /** The model searched: its factors and its column counts. */
    val problem: Problem,
    /** The domain each integer column moves over, in column order. Read only. */
    val domains: Array<IntDomain>,
    private val rootPins: (Assumptions, ExecutionControl) -> Assumptions?,
    /** Whether an assignment refuted by [pinsUnder] refutes the model, so local search may report it
     *  infeasible. False when the domains were not declared by the model. */
    val refutesModel: Boolean,
    /** Whether random values are drawn near a column's current value rather than uniformly over its domain:
     *  set for domains whose endpoints a caller chose, where uniform draws land arbitrarily far out. */
    val anchoredSampling: Boolean,
    internal val selection: PreparedFactorProjections? = problem.attachedFactorProjections(),
) {
    internal fun openProjection(): LocalSearchProblem = selection?.let {
        LocalSearchProblem(problem, it, domains)
    } ?: LocalSearchProblem(problem, domains)

    /**
     * The pins [assumptions] imply together with the root's own, or `null` when root reasoning refutes them. A
     * `null` is a proof only under [refutesModel].
     */
    fun pinsUnder(assumptions: Assumptions): Assumptions? = pinsUnder(assumptions, ExecutionControl.Never)

    @InternalKlauseApi
    fun pinsUnder(assumptions: Assumptions, cancellation: ExecutionControl): Assumptions? =
        rootPins(assumptions, cancellation)

    /** The two ways a model reaches local search. */
    companion object {
        /**
         * The finite model [problem], over its root-propagated domains and under its root deductions. A scheduling
         * factor's column whose domain is wide moves over its [scheduleWindow] instead, and then nothing local search
         * concludes refutes the model: a refutation inside the window is not one of the model.
         */
        fun of(problem: BakedProblem): LocalSearchModel = of(problem, LocalSearchTuning.DEFAULT.scheduleWindow)

        @InternalKlauseApi
        fun of(problem: BakedProblem, scheduleWindow: Long): LocalSearchModel {
            val root = problem.rootIntDomainsInPlace
            val domains = scheduleWindows(problem, root, scheduleWindow)
            return LocalSearchModel(
                problem = problem,
                domains = domains,
                rootPins = { assumptions, cancellation -> problem.rootPins(assumptions, cancellation) },
                refutesModel = domains === root,
                anchoredSampling = false,
            )
        }

        /**
         * A model whose integer columns may be open, searched over [domains]: each column's declared range with
         * every open side replaced by an endpoint the caller chose. Those endpoints bound where local search
         * looks, not what the model admits, so nothing here refutes it and no root reasoning pins a column. A
         * domain too wide to index is searched through its [searchWindow].
         */
        fun open(problem: Problem, domains: Array<IntDomain>): LocalSearchModel {
            require(domains.size == problem.numIntVars) {
                "${domains.size} search domains for ${problem.numIntVars} integer columns"
            }
            return LocalSearchModel(
                problem,
                searchWindows(domains),
                rootPins = { assumptions, _ -> assumptions },
                refutesModel = false,
                anchoredSampling = true,
            )
        }

        /** Open heuristic domains with the mechanism descriptors captured for [problem]. */
        fun open(
            problem: Problem,
            selection: PreparedFactorProjections,
            domains: Array<IntDomain> = Array(problem.numIntVars) { problem.declaredSearchDomain(it) },
        ): LocalSearchModel {
            selection.requireSource(problem)
            require(domains.size == problem.numIntVars)
            return LocalSearchModel(
                problem, searchWindows(domains), { assumptions, _ -> assumptions }, false, true, selection,
            )
        }

        /** [open] over [problem]'s declared ranges, every open side replaced by the edge of the 64-bit range. */
        fun open(problem: Problem): LocalSearchModel =
            open(problem, Array(problem.numIntVars) { problem.declaredSearchDomain(it) })
    }
}

private fun Problem.declaredSearchDomain(v: Int): IntDomain {
    intDomainOrNull(v)?.let { return it }
    val bounds = intBounds
    val lo = if (bounds.hasLower(v)) bounds.lower(v) else Long.MIN_VALUE
    val hi = if (bounds.hasUpper(v)) bounds.upper(v) else Long.MAX_VALUE
    return IntDomain(lo, hi)
}

// Only the built-in scheduling scorer needs wide Cumulative columns windowed.
private fun scheduleWindows(
    problem: BakedProblem,
    domains: Array<IntDomain>,
    scheduleWindow: Long,
): Array<IntDomain> {
    if (domains.isEmpty()) return domains
    val selection = problem.factorProjections
    val windowed = problem.factors.indices.filter {
        problem.factors[it] is Cumulative && selection?.usesBuiltInScoring(it) != false
    }.flatMap { problem.factors[it].intVars.asIterable() }
        .filter { !isNarrow(domains[it]) }
    if (windowed.isEmpty()) return domains
    return domains.copyOf().also { copy -> for (v in windowed) copy[v] = scheduleWindow(domains[v], scheduleWindow) }
}

private fun BakedProblem.rootPins(assumptions: Assumptions, cancellation: ExecutionControl): Assumptions? {
    val root = rootDeductions
    if (root is PropagationResult.Unsat) return null
    root as PropagationResult.Implied
    if (assumptions.isEmpty && assumptions.deductions.isEmpty) {
        return if (root.isEmpty && root.deductions.isEmpty) Assumptions.None else root.toAssumptions()
    }
    if (cancellation()) return assumptions
    val propagated = rootBaker?.propagate(this, assumptions, cancellation)
    if (propagated != null) {
        return when (propagated) {
            is PropagationResult.Unsat -> null
            is PropagationResult.Implied -> assumptions.mergedWith(propagated.toAssumptions())
        }
    }
    if (root.isEmpty && root.deductions.isEmpty) return assumptions
    val asImplied = PropagationResult.Implied(
        assumptions.boolKeys,
        assumptions.boolValues,
        assumptions.intKeys,
        assumptions.intValues,
        assumptions.deductions,
    )
    return when (val merged = root.merge(asImplied)) {
        is PropagationResult.Unsat -> null
        is PropagationResult.Implied -> merged.toAssumptions()
    }
}
